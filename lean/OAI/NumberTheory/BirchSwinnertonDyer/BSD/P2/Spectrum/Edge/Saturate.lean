module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Tape
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]

open Cardinal

/-!
# Saturation

Use countably many rounds. At each, close under free additions within the active
rows and then use the next batch to satisfy split requests on that
stage. Stages don't move any tapes off those rows. Every request in the
union already has all its premises in a single stage.
-/

variable {M : Arena Op} {D : Market Op d}

/-- Saturated tape. -/
structure Market.Full (D : Market Op d) (T : Tape M d) : Prop where
  closed : D.Closed T
  based : Based T
  split (q : Request M d) : q.need ∈ T → ∃ x, q.gift x ⊆ T

/-- Taps on the active rows. -/
def active (s : Set M.Row) : Tape M d :=
  {t | ∀ x ∉ s, M.Fresh x t.1}

omit [Fintype d] in section

theorem active_mono : Monotone (active (M := M) (d := d)) :=
  fun _ _ h _ ht x hx => ht x (mt (@h x) hx)

variable {s : Set M.Row}

theorem active_fresh {S : Book M d} (h : ↑S ⊆ active (d := d) s) {x} (hx : x ∉ s) :
    Fresh x S :=
  fun _ ht => h ht x hx

theorem active_zero {t : Tag d} : (0,t) ∈ active s := by
  intro _ _ _ hi
  simp [Arena.coeff] at hi

end

namespace Market

variable {O : Book M d} {g : ℝ}

/-- Stage invariant; usable also for initializing saturation. -/
structure Stage (D : Market Op d) (T : Tape M d) (G : Book M d → ℝ → Prop)
    (s : Set M.Row) : Prop where
  good : ∀ ⦃O g⦄, G O g → D.Good T O g
  obj : ∀ ⦃O g⦄, G O g → ↑O ⊆ active (d := d) s
  sub : T ⊆ active s
  row (x : M.Row) : x ∈ s → ∃ a, (M.X x,base a) ∈ T

namespace Stage

variable {T : Tape M d} {s : Set M.Row}
variable {G : Book M d → ℝ → Prop}

theorem close (h : D.Stage T G s) :
    ∃ U, T ⊆ U ∧ D.Stage U G s ∧ D.ClosedIn U (active s) := by
  obtain ⟨U,hTU,hu,hg,hc⟩ := D.close_in h.sub
  exact ⟨_, hTU, ⟨fun _ _ ho => hg (h.good ho),h.obj,hu, fun x hx => (h.row x hx).imp fun _ h => hTU h⟩, hc⟩

theorem batch {I : Type v} (h : D.Stage T G s) {s' : Set M.Row} (hs : s ⊆ s')
    (q : I → Request M d) (hq : ∀ i, (q i).need ∈ T)
    (e : (Σ i, Fin (q i).n) ≃ ↥(s' \ s)) :
    ∃ U, T ⊆ U ∧ D.Stage U G s' ∧ ∀ i, ∃ x, (q i).gift x ⊆ U := by
  let x (i : I) (j) := (e ⟨i,j⟩).val
  let F (w : Finset I) : Tape M d := T ∪ ⋃ i ∈ w, (q i).gift (x i)
  have hxi (i) : Function.Injective (x i) :=
    fun _ _ he => by simpa using e.injective (Subtype.ext he)
  have hfresh (w : Finset I) (y : M.Row) (hy : y ∉ s)
      (hn : ∀ i ∈ w, ∀ j, y ≠ x i j) :
      ∀ t ∈ F w, M.Fresh y t.1 := by
    intro t ht
    rcases ht with ht|ht
    · exact h.sub ht y hy
    obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp ht
    have hf (j) := M.fresh_X (hn i hi j)
    rcases ht with ht|⟨_,rfl⟩
    · exact fresh_run hf _ ht
    · change M.Fresh y ((q i).diff (x i))
      rw [Request.diff, sub_eq_add_neg]
      exact (fresh_lc hf _).add (h.sub (hq i) y hy).neg
  have hg (w) : ∀ O g, G O g → D.Good (F w) O g := by
    intro O g ho
    induction w using Finset.induction with
    | empty => simpa [F] using h.good ho
    | @insert i w hi ih =>
      have hf : F (insert i w) = F w ∪ (q i).gift (x i) := by
        unfold F
        rw [Finset.set_biUnion_insert, Set.union_assoc, Set.union_comm _ (⋃ i ∈ w, _)]
      rw [hf]
      refine ih.split (q i) (Or.inl (hq i)) (hxi i) (fun j => hfresh _ _ (e ⟨i,j⟩).property.2 ?_)
        (fun j => active_fresh (h.obj ho) (e ⟨i,j⟩).property.2)
      intro k hk l he
      exact hi ((show i = k from congrArg Sigma.fst (e.injective (Subtype.ext he))) ▸ hk)
  have hm : Monotone F := fun _ _ hw => Set.union_subset_union Set.Subset.rfl
    (Set.iUnion₂_subset fun x h _ ht => Set.mem_iUnion₂.mpr ⟨x,hw h,ht⟩)
  let U := ⋃ w, F w
  have hu : T ⊆ U := Set.subset_union_left.trans (Set.subset_iUnion F ∅)
  have hx (i) : (q i).gift (x i) ⊆ U := fun _ ht =>
    Set.mem_iUnion.mpr ⟨{i},Or.inr (Set.mem_iUnion₂.mpr ⟨i,by simp,ht⟩)⟩
  refine ⟨U, hu, ⟨fun _ _ ho => good_union hm.directed_le fun w => hg w _ _ ho,
    fun _ _ ho => (h.obj ho).trans (active_mono hs), Set.iUnion_subset ?_,?_⟩,
    fun i => ⟨_,hx i⟩⟩
  · intro w t ht y hy
    exact hfresh w y (fun h => hy (hs h))
      (fun i _ j => ne_of_mem_of_not_mem (e ⟨i,j⟩).property.1 hy |>.symm) t ht
  · intro y hy
    by_cases hys : y ∈ s
    · exact (h.row _ hys).imp fun _ h => hu h
    obtain ⟨⟨i,j⟩,he⟩ := e.surjective ⟨y,hy,hys⟩
    rw [← show x i j = y from congrArg Subtype.val he]
    exact ⟨_, hx i (Or.inl ((q i).row _ j))⟩

theorem next (h : D.Stage T G s) (hc : D.ClosedIn T (active s))
    {s' : Set M.Row} (hs : s ⊆ s') (hb : #(Request M d) ≤ #M.Row)
    (hd : #M.Row ≤ #(↥(s' \ s))) :
    ∃ U, D.Stage U G s' ∧ D.ClosedIn U (active s') ∧ T ⊆ U ∧
      ∀ q : Request M d, q.need ∈ T → ∃ x, q.gift x ⊆ U := by
  let Q := {q : Request M d // q.need ∈ T}
  let dummy : Q :=
    ⟨⟨0,map_zero _,0,mainPage,1,fun _ => ∅,
      ae_of_all _ (fun _ hx => ⟨0,by simpa⟩)⟩,
      hc _ active_zero offer_zero⟩
  let q (i : Q × M.Row) := i.1.val
  let Slot := Σ i, Fin (q i).n
  have hslot : #Slot = #M.Row := by
    let f (s : Slot) := (s.1,(s.2 : ℕ))
    have hi : Function.Injective f := by
      rintro ⟨i,j⟩ ⟨k,l⟩ he
      change (i,j.val) = (k,l.val) at he
      injection he with h g
      subst k
      rw [Fin.ext g]
    apply le_antisymm
    · have hi' : #(Q × M.Row) ≤ #M.Row := by
        rw [mk_prod, lift_id,lift_id]
        exact (mul_le_mul_left ((mk_subtype_le _).trans hb) _).trans_eq
          (mul_eq_self (aleph0_le_mk _))
      refine (mk_le_of_injective hi).trans ?_
      rw [mk_prod,lift_uzero,mk_nat,lift_aleph0]
      exact (mul_le_mul' hi' (aleph0_le_mk _)).trans_eq (mul_eq_self (aleph0_le_mk _))
    · exact mk_le_of_injective (f := fun x => (⟨(dummy,x),⟨0,Nat.zero_lt_one⟩⟩ : Slot))
        (fun _ _ he => congrArg (fun s : Slot => s.1.2) he)
  obtain ⟨e⟩ := Cardinal.eq.mp (hslot.trans (le_antisymm hd (mk_subtype_le _)))
  obtain ⟨V,hTV,hV,hq⟩ := h.batch hs q (fun i => i.1.property) e
  obtain ⟨U,hVU,hU,hc⟩ := hV.close
  refine ⟨U,hU,hc,hTV.trans hVU, fun r hr => ?_⟩
  obtain ⟨x,hx⟩ := hq (⟨r,hr⟩, Classical.ofNonempty)
  exact ⟨x,hx.trans hVU⟩

theorem saturate_chain {r : ℕ → Set M.Row} (h : D.Stage T G (r 0))
    (hr : Monotone r) (ha : (⋃ n, r n) = Set.univ)
    (hb : #(Request M d) ≤ #M.Row)
    (hd : ∀ n, #M.Row ≤ #(↥(r (n+1) \ r n))) :
    ∃ V, T ⊆ V ∧ (∀ ⦃O g⦄, G O g → D.Good V O g) ∧ D.Full V := by
  obtain ⟨T₀,h₀,hT,hc⟩ := h.close
  let A (n : ℕ) := {U // D.Stage U G (r n) ∧ D.ClosedIn U (active (r n))}
  have step n (u : A n) : ∃ v : A (n+1), u.val ⊆ v.val ∧
      ∀ q : Request M d, q.need ∈ u.val → ∃ x, q.gift x ⊆ v.val :=
    let ⟨_,h1,h2,h3,h4⟩ := u.property.1.next u.property.2 (hr (Nat.le_succ _)) hb (hd n)
    ⟨⟨_,h1,h2⟩,h3,h4⟩
  choose f hf hf' using step
  let u : ∀ n, A n := Nat.rec ⟨T₀,hT,hc⟩ f
  let U n := (u n).val
  have hm : Monotone U := monotone_nat_of_le_succ (fun n => hf n _)
  have hs n : D.Stage (U n) G (r n) := (u n).property.1
  let V := ⋃ n, U n
  have sub n : U n ⊆ V := Set.subset_iUnion U n
  have hc : D.Closed V := by
    rintro t ⟨s,hsv,hc⟩
    obtain ⟨n,hn⟩ := finite_stage hm.directed_le hsv
    obtain ⟨m,hv⟩ := finite_stage hr.directed_le (s := M.vars t.1) (by rw [ha]; simp)
    have ht : t ∈ active (r m) := fun x hx =>
      (M.fresh_iff ..).mpr (fun h => hx (hv h))
    apply sub (max n m)
    exact (u _).property.2 t (active_mono (hr (le_max_right ..)) ht)
      ⟨s, hn.trans (hm (le_max_left ..)), hc⟩
  refine ⟨V,h₀.trans (sub 0),fun _ _ ho => good_union hm.directed_le (fun n => (hs n).good ho),
    hc,hc.based (fun x => ?_),fun q hq => ?_⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show x ∈ (⋃ n, r n) by rw [ha]; trivial)
    exact ((hs n).row _ hn).imp fun _ h => sub n h
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hq
    obtain ⟨x,hx⟩ := hf' n (u n) q hn
    exact ⟨x,hx.trans (sub (n+1))⟩

theorem saturate (h : D.Stage T G s)
    (hs : #(↥(sᶜ)) = #M.Row)
    (hb : #(Request M d) ≤ #M.Row) :
    ∃ V, T ⊆ V ∧ (∀ ⦃O g⦄, G O g → D.Good V O g) ∧ D.Full V := by
  have he : #(↥((s : Set M.Row)ᶜ)) = #(ℕ × M.Row) := by
    rw [hs, mk_prod]; simp
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let r (n : ℕ) : Set M.Row := {x | ∀ h : x ∉ s, (e ⟨x,h⟩).1 < n}
  have rz : r 0 = s := by ext; simp [r]
  apply saturate_chain (r := r)
  · rwa [rz]
  · exact fun _ _ hn _ hx h => (hx h).trans_le hn
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ s
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [rz]⟩
    · exact Set.mem_iUnion.mpr ⟨(e ⟨x,hx⟩).1 + 1, fun _ => Nat.lt_succ_self _⟩
  · exact hb
  · intro n
    let f (x : M.Row) := e.symm (n,x)
    have hf x : (f x).val ∈ r (n+1) \ r n := by
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp [f]
      · simpa [f] using h (f x).property
    refine (mk_le_of_injective (f := fun x => ⟨_, hf x⟩) ?_)
    intro x y h
    have hh : f x = f y := Subtype.ext (congrArg (fun z : ↥(r (n+1) \ r n) => z.val) h)
    exact (Prod.mk.inj (e.symm.injective hh)).2

end Stage

/-! ## Seeding the tape -/

variable {S : Book M d} {R : Cell d} {a b c : ℝ}

def rmass (s : Set (Plane d)) : ℝ :=
  ∫ x in s, x.1 ∂lam d

theorem radialGain (ha : 0 < a) (hc : c ∈ Set.Icc 0 2) :
    gain a R ⟨2,0⟩ ⟨c,0⟩ =
      (region a R).indicator (fun x => (2-c)*x.1) := by
  ext x
  by_cases hx : x ∈ region a R
  · simp only [gain, Set.indicator_of_mem hx, Form.level_mk,max_eq_left hc.1,
      max_eq_left (by norm_num : (0:ℝ) ≤ 2)]
    exact (max_eq_left (by nlinarith [ha.trans hx.1,hc.2])).trans (by ring)
  · simp [gain,hx]

theorem radialPrice (ha : 0 < a) (hc : c ∈ Set.Icc 0 2) :
    price a R ⟨2,0⟩ ⟨c,0⟩ = (2-c) * rmass (region a R) := by
  rw [price, radialGain ha hc, integral_indicator (measurable_region ..), integral_const_mul]
  rfl

variable {x : M.Row} {P : Page d}

def seed (P : Page d) (x : M.Row) (R : Cell d) (b : ℝ) : Book M d :=
  put (M.X x) P (pack R (-2*b) ⟨2,0⟩)

theorem Gap.seed_step (h : D.Gap S O g) (hx : Fresh x S) (ho : Fresh x O)
    (hc : c ∈ Set.Icc 0 2) (hb : ∀ y ∈ region D.a R, y.1 ≤ b) :
    D.Gap (S ∪ seed P x R b) (insert (M.X x, mark ⟨c,0⟩) O)
      (g + (2-c) * rmass (region D.a R)) := by
  rw [seed,← radialPrice D.pos hc]
  refine h.start hx ho ?_ _
  intro y hy
  simp
  linarith only [hb y hy]

variable {I : Type*} (P : I → Page d) (X : I → M.Row) (r : I → Cell d) (b : ℝ)

def obj (c : ℝ) (w : Finset I) : Book M d := w.image (fun i => (M.X (X i), mark ⟨c,0⟩))

def launch (w : Finset I) := w.biUnion fun i => seed (P i) (X i) (r i) b

omit [Fintype d] in section

theorem active_obj (w : Finset I) :
    ↑(obj (d := d) X c w) ⊆ active (M := M) (d := d) (w.image X) := by
  intro t ht y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  exact M.fresh_X (fun he => hy (he ▸ Finset.mem_image_of_mem _ hi))

theorem active_launch (w : Finset I) :
    ↑(launch P X r b w) ⊆ active (M := M) (d := d) (w.image X) := by
  intro t ht y hy
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ht
  have hf : M.Fresh y (M.X (X i)) :=
    M.fresh_X (fun he => hy (he ▸ Finset.mem_image_of_mem _ hi))
  exact fresh_put hf _ h

end

theorem launch_stage (D : Market Op d) (hinj : Function.Injective X)
    (hb : ∀ i y, y ∈ region D.a (r i) → y.1 ≤ b)
    (w : Finset I) :
    D.Stage (launch P X r b w) (fun O g => ∃ c ∈ Set.Icc 0 2, O = obj X c w ∧
      g = (2-c) * ∑ i ∈ w, rmass (region D.a (r i))) (w.image X) := by
  refine ⟨?_, ?_, active_launch .., ?_⟩
  · rintro _ _ ⟨c,hc,rfl,rfl⟩
    apply Gap.good
    induction w using Finset.induction with
    | empty => simpa [launch,obj] using D.gap_empty
    | @insert i w hi ih =>
      have hx : X i ∉ w.image X := by simpa [hinj.eq_iff]
      unfold launch obj
      rw [Finset.biUnion_insert, Finset.union_comm, Finset.image_insert,
        Finset.sum_insert hi, mul_add, add_comm]
      exact ih.seed_step (active_fresh (active_launch ..) hx)
        (active_fresh (active_obj ..) hx) hc (hb i)
  · rintro _ _ ⟨_,_,rfl,rfl⟩; exact active_obj ..
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_, Finset.mem_biUnion.mpr ⟨i,hi,in_put base_pack⟩⟩

end Market
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
