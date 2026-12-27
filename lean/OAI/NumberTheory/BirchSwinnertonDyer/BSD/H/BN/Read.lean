module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Cheap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Reading signals on frequency sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z}
variable {w r : World v} {x y : Run v}

def place (c : ι → Base) (P : Page) (i : ι) (d : Plane) : Point :=
  P.place (d + Base.plane (c i))

def off (c : ι → Base) (P : Page) (d : Plane) (i : ι) : Point :=
  place c P i d

lemma place_iso (c : ι → Base) (P : Page) (i : ι) : Isometry (place c P i) :=
  P.isometry.comp (isometry_add_right _)

@[simp] lemma place_zero (c : ι → Base) (P : Page) (i) :
    place c P i 0 = locs c i := by simp [place,Base.plane]

@[simp] lemma off_zero (c : ι → Base) (P : Page) :
    off c P 0 = locs c := funext (place_zero _ _)

lemma place_as_map (c : ι → Base) (P : Page) (i d) :
    place c P i d = Space.map (· + c i) (P.place d) :=
  P.place_add_ofBase _ _

abbrev freq (z : Zoom ι) (i : ι) : Measure Plane := nu (z.t i)

lemma ae_freq (z : Zoom ι) (i) : ae (freq z i) = ae volume := ae_nu (tpos _)

structure Cost (z : Zoom ι) (f : ι → Plane → ℝ) (d : ℝ) : Prop where
  integrable : ∀ᶠ i in z.ul, Integrable (f i) (freq z i)
  nonneg : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, 0 ≤ f i q
  tendsto : Tendsto (fun i => ∫ q, f i q ∂freq z i) z.ul (𝓝 d)

lemma Cost.zero : Cost z (fun _ _ => 0) 0 :=
  ⟨by simp, by simp, by simp⟩

lemma Cost.add {f g : ι → Plane → ℝ} {a b}
    (h : Cost z f a) (k : Cost z g b) : Cost z (fun i q => f i q + g i q) (a+b) := by
  have both := h.integrable.and k.integrable
  constructor
  · exact both.mono fun _ p => p.1.add p.2
  · filter_upwards [h.nonneg,k.nonneg] with _ u v
    filter_upwards [u,v] with _ u v using add_nonneg u v
  · apply (h.tendsto.add k.tendsto).congr'
    filter_upwards [both] with _ p using (integral_add p.1 p.2).symm

lemma Cost.fixed {f : Plane → ℝ} (h : Integrable f Lam)
    (k : ∀ᵐ q ∂volume, 0 ≤ f q) : Cost z (fun _ => f) (∫ q, f q ∂Lam) :=
  ⟨.of_forall fun _ => integrable_nu _ h, .of_forall fun _ => k,
    (tendsto_nu h).comp z.grow⟩

section Span

variable {L : Type} {s t : Tape K L} {f : Plane → Point}
  {x : Vec K L} {a b : ℝ} {q : Plane}

lemma in_span (d : Pair Plane) (mem : (x,d.mapX f) ∈ s) (le : a ≤ d.eval q) :
    x ∈ Bose.span s f q a :=
  AddSubgroup.subset_closure ⟨d,mem,le⟩

lemma span_le (h : s ⊆ t) (l : b ≤ a) :
    Bose.span s f q a ≤ Bose.span t f q b := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨d,m,e⟩
  exact in_span d (h m) (l.trans e)

lemma span_lower (l : b ≤ a) : Bose.span s f q a ≤ Bose.span s f q b :=
  span_le (List.Subset.refl _) l

end Span

/-- The signal can be recovered by integer linear combinations of taps above
the given profile on S, allowing free auxiliary taps and deficit of vanishing cost.
Neither `S` nor `f` need be measurable. -/
def Read (w : World v) (c : ι → Base) (P : Page) (S : Set Plane) (x : Run v)
    (f : Plane → ℝ) : Prop :=
  ∃ s : World v, Free w s ∧ ∃ e, Cost z e 0 ∧
    ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, q ∈ S →
      x i ∈ Bose.span (s.t i) (place c P i) q (f q - e i q)

variable {c c' : ι → Base} {P : Page}
  {S T R : Set Plane} {f g k : Plane → ℝ} {b : ℝ} {d : Plane}

namespace Read

lemma mono (h : Read w c P S x f) (l : w ≤ r) : Read r c P S x f := by
  rcases h with ⟨s,hs,m⟩
  exact ⟨s,hs.mono l,m⟩

lemma of_free {s : World v} (h : Free w s)
    (k : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, q ∈ S →
      x i ∈ Bose.span (s.t i) (place c P i) q (f q)) :
    Read w c P S x f :=
  ⟨s,h,_,Cost.zero,by simpa⟩

lemma zero : Read w c P S 0 f :=
  of_free (.self w) (by simp)

lemma lower (h : Read w c P S x f)
    (l : ∀ᵐ q ∂volume, q ∈ T → q ∈ S ∧ g q ≤ f q) :
    Read w c P T x g := by
  rcases h with ⟨s,hs,e,he,h⟩
  refine ⟨s,hs,e,he,?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi,l] with q h l m
  exact span_lower (sub_le_sub (l m).2 le_rfl) (h (l m).1)

lemma restrict (h : Read w c P S x f) (l : T ⊆ S) :
    Read w c P T x f :=
  h.lower (.of_forall fun _ m => ⟨l m,le_rfl⟩)

lemma weaken (h : Read w c P S x f) (l : ∀ q ∈ S, g q ≤ f q) :
    Read w c P S x g :=
  h.lower (.of_forall fun _ m => ⟨m,l _ m⟩)

lemma null (l : ∀ᵐ q ∂volume, q ∉ S) : Read w c P S x f :=
  of_free (.self w) (.of_forall fun _ => l.mono fun _ n m => (n m).elim)

lemma neg (h : Read w c P S x f) : Read w c P S (-x) f := by
  rcases h with ⟨s,hs,e,he,h⟩
  exact ⟨s,hs,e,he,h.mono fun _ hi => hi.mono fun _ h m => neg_mem (h m)⟩

private lemma joint (h : Read w c P S x f) (k : Read w c P T y g) :
    ∃ s : World v, Free w s ∧ ∃ e, Cost z e 0 ∧
      ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,
        (q ∈ S → x i ∈ Bose.span (s.t i) (place c P i) q (f q - e i q)) ∧
        (q ∈ T → y i ∈ Bose.span (s.t i) (place c P i) q (g q - e i q)) := by
  rcases h with ⟨s,hs,a,ha,h⟩
  rcases k with ⟨t,ht,b,hb,k⟩
  refine ⟨s ++ t,hs.append ht,fun i q => a i q + b i q,by simpa using ha.add hb,?_⟩
  filter_upwards [h,k,ha.nonneg,hb.nonneg] with i h k a b
  filter_upwards [h,k,a,b] with _ h k a b
  exact ⟨fun m => span_le (fun _ => List.mem_append_left _) (by linarith) (h m),
    fun m => span_le (fun _ => List.mem_append_right _) (by linarith) (k m)⟩

lemma add (h : Read w c P S x f) (l : Read w c P S y f) :
    Read w c P S (x+y) f := by
  obtain ⟨s,hs,e,he,m⟩ := h.joint l
  exact ⟨s,hs,e,he,m.mono fun _ hi => hi.mono fun _ p m => add_mem (p.1 m) (p.2 m)⟩

lemma sub (h : Read w c P S x f) (l : Read w c P S y f) :
    Read w c P S (x-y) f := by rw [sub_eq_add_neg]; exact h.add l.neg

lemma glue (h : Read w c P S x f) (l : Read w c P T x g)
    (cover : ∀ᵐ q ∂volume, q ∈ R → (q ∈ S ∧ k q ≤ f q) ∨ (q ∈ T ∧ k q ≤ g q)) :
    Read w c P R x k := by
  obtain ⟨s,hs,e,he,m⟩ := h.joint l
  refine ⟨s,hs,e,he,?_⟩
  filter_upwards [m] with i hi
  filter_upwards [hi,cover] with q p cv m
  rcases cv m with a|a
  · exact span_lower (sub_le_sub a.2 le_rfl) (p.1 a.1)
  · exact span_lower (sub_le_sub a.2 le_rfl) (p.2 a.1)

lemma cover (h : Read w c P S x f) (l : Read w c P T x f)
    (cv : ∀ q ∈ R, q ∈ S ∪ T) : Read w c P R x f :=
  h.glue l (.of_forall fun q m => (cv q m).imp (fun s => ⟨s,le_rfl⟩) (fun t => ⟨t,le_rfl⟩))

lemma total (h : Read w c P S x f) (l : Read w c P Sᶜ x f) :
    Read w c P Set.univ x f :=
  h.cover l (by simp)

lemma shift {d : Base} (h : Read w c P S x f)
    (eq : ∀ᶠ i in z.ul, c' i = c i + d) (le : ∀ q ∈ S, g q + ⟪Base.plane d,q⟫ ≤ f q) :
    Read w c' P S x g := by
  rcases h with ⟨s,hs,e,he,h⟩
  refine ⟨s,hs,e,he,?_⟩
  filter_upwards [h,eq] with i hi eq
  filter_upwards [hi] with q h m
  refine SetLike.le_def.mp ?_ (h m)
  apply AddSubgroup.closure_mono
  rintro y ⟨a,mem,l⟩
  refine ⟨(a.1 - Base.plane d, a.2),?_,?_⟩
  · change (_,P.place (_ + _),_) ∈ _
    rw [eq,map_add,show a.1 - Base.plane d + (Base.plane (c i) + Base.plane d) =
      a.1 + Base.plane (c i) by abel]
    exact mem
  · simp only [Pair.eval, inner_sub_left] at l ⊢
    linarith [le q m]

end Read

lemma Cheap.read_var {d : ι → Plane} (h : Cheap w (fun i => place c P i (d i)) b x)
    (l : ∀ᶠ i in z.ul, ∀ q ∈ S, f q ≤ b + ⟪d i,q⟫) :
    Read w c P S x f := by
  refine Read.of_free h ?_
  filter_upwards [l] with i hi
  refine .of_forall fun q m => in_span (d i,b) (List.mem_singleton_self _) ?_
  simpa only [Pair.eval,add_comm b] using hi q m

lemma Cheap.read (h : Cheap w (off c P d) b x) :
    Read w c P S x (fun q => b + ⟪d,q⟫) :=
  Cheap.read_var (d := fun _ => d) h (.of_forall fun _ _ _ => le_rfl)

lemma Cheap.flat (h : Cheap w (locs c) b x) :
    Read w c P S x (fun _ => b) := by
  rw [← off_zero c P] at h
  simpa using (h.read (S := S))

namespace Read

/-- Use a reading as input for one of the single-shot upper bounds. -/
lemma spend (h : Read w c P Set.univ x f)
    {m : ι → Plane → ℝ} (hg : Integrable g Lam)
    (ng : ∀ᵐ q ∂volume, 0 ≤ g q)
    (bound : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, m i q - g q ≤ f q) :
    ∃ s : World v, Free w s ∧ ∃ e, Cost z e (∫ q, g q ∂Lam) ∧
      ∀ᶠ i in z.ul, ∀ᵐ q ∂freq z i, 0 ≤ e i q ∧
        x i ∈ Bose.span ((s ++ w).t i) (place c P i) q (m i q - e i q) := by
  rcases h with ⟨s,hs,e,he,h⟩
  have tot := he.add (Cost.fixed hg ng)
  rw [zero_add] at tot
  refine ⟨s,hs,_,tot,?_⟩
  filter_upwards [h,tot.nonneg,bound] with i h n l
  rw [ae_freq]
  filter_upwards [h,n,l] with q h n l
  exact ⟨n,span_le (fun _ => List.mem_append_left _) (by linarith) (h trivial)⟩

lemma toll (h : Read w c P Set.univ x f) (hg : Integrable g Lam)
    (ng : ∀ᵐ q ∂volume, 0 ≤ g q)
    (bound : ∀ᵐ q ∂volume, b + ⟪d,q⟫ - g q ≤ f q) :
    Toll w (tap x fun i => (off c P d i,b)) 0 (∫ q, g q ∂Lam) := by
  let a : Pair Plane := (d,b)
  have l : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume, a.eval q - g q ≤ f q :=
    .of_forall fun _ => by simpa [a,Pair.eval,add_comm b] using bound
  obtain ⟨s,hs,e,he,u⟩ := h.spend hg ng (m := fun _ => a.eval) l
  refine Toll.drop ?_ hs.toll
  apply Cap.of_limit he.tendsto
  filter_upwards [u,he.integrable,v.ok] with i u inte ok
  rw [Pi.zero_apply,zero_add]
  exact Bose.price_read ok.realizes (tpos (z.t i)) (place_iso c P i) (v.s i).bg loc (a := a) inte u

lemma flat_toll (h : Read w c P Set.univ x (fun q => b - g q))
    (hg : Integrable g Lam) (ng : ∀ᵐ q ∂volume, 0 ≤ g q) :
    Toll w (tap x fun i => (locs c i,b)) 0 (∫ q, g q ∂Lam) := by
  rw [← off_zero c P]
  exact h.toll hg ng (by simp)

lemma cheap (h : Read w c P Set.univ x (fun q => b + ⟪d,q⟫)) :
    Cheap w (off c P d) b x := by
  intro _ l
  simpa using (h.mono l).toll (d := d) (b := b)
    (integrable_zero _ _ _) (by simp) (by simp)

lemma cheap_flat (h : Read w c P Set.univ x (fun _ => b)) :
    Cheap w (locs c) b x := by
  rw [← off_zero c P]
  exact cheap (by simpa)

end Read

namespace Shot

def value (σ : Shot K) (t : Temp) (s : Tape K σ.L) : EReal :=
  (σ.bg * Bose.fac t loc s).price σ.p

variable {σ : Shot K} {t : Temp} {s m : Tape K σ.L}

lemma value_mono (h : s ⊆ m) : σ.value t s ≤ σ.value t m :=
  Bose.price_mono _ _ _ _ h

lemma batch (h : ∀ a ∈ m, ∀ r, s ⊆ r → σ.value t (a :: r) ≤ σ.value t r) :
    σ.value t (m ++ s) ≤ σ.value t s := by
  induction m with
  | nil => exact le_rfl
  | cons a m ih =>
    exact (h a List.mem_cons_self _ (List.subset_append_right m s)).trans
      (ih fun _ b => h _ (.tail _ b))

lemma value_smul (ok : LocalTF t σ.p) {p : Point} {a b : ℝ} {x : Vec K σ.L} {r : K}
    (mem : (x,p,b) ∈ s) (h : Deep a r) :
    σ.value t ((r • x,p,a+b) :: s) ≤ σ.value t s := by
  have sc : r • x = Signal.C (fun _ => r) * x := by
    rw [Algebra.smul_def]
    congr 1
  rw [sc]
  let u : Tape K σ.L := (Signal.C (fun _ => r),p,a) :: s
  refine le_trans (b := σ.value t ((Signal.C (fun _ => r) * x,p,a+b) :: u)) (value_mono ?_) ?_
  · exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl s))
  · refine le_of_eq (Eq.trans (b := σ.value t u) ?_ ?_)
    · exact Bose.price_mul _ _ _ _ List.mem_cons_self (.tail _ mem)
    · exact Bose.price_held _ _ _ _ (fun _ _ _ => rfl) (fun _ => (temp_iff ok).mpr h)

end Shot

lemma Read.smul {r : K} {a : ℝ} (h : Read w c P S x f) (d : Deep a r) :
    Read w c P S (r • x) (fun q => a + f q) := by
  rcases h with ⟨s,hs,e,he,h⟩
  let m : World v :=
    ⟨fun i => (s.t i).map fun u => (r • u.1,u.2.1,a+u.2.2)⟩
  refine ⟨m,?_,e,he,?_⟩
  · apply Free.import_taps hs
    intro _ _ l
    apply Cap.of_le
    filter_upwards [World.le.mp l,v.ok] with i l ok
    refine Shot.batch (σ := v.s i) ?_
    intro u mem t incl
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mem
    exact Shot.value_smul ok (incl (l my)) d
  · filter_upwards [h] with i hi
    filter_upwards [hi] with q h z
    rw [Pi.smul_apply]
    refine AddSubgroup.closure_induction (p := fun y _ => r • y ∈
      Bose.span (m.t i) (place c P i) q (a + f q - e i q)) ?_ ?_ ?_ ?_ (h z)
    · rintro y ⟨d,m,l⟩
      apply in_span (d.1,a+d.2) (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp only [Pair.eval] at *
      linarith
    · rw [smul_zero]; exact zero_mem _
    · intros; rw [smul_add]; exact add_mem ‹_› ‹_›
    · intros; rw [smul_neg]; exact neg_mem ‹_›

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
