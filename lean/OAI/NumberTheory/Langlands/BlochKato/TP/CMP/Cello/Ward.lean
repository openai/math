module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Patch

/-!
# Locality in relative lag space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {I J : Finset ℕ} {t u v : Times} {e f : ℝ} {U V : Area}
  {D : Deck} {A : Pack D} {m m' : ℝ}

/-- Relative lags at u within e of those at t. -/
def Near (I : Finset ℕ) (t : Times) (e : ℝ) (u : Times) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, |(u i - u j) - (t i - t j)| ≤ e

namespace Near

lemma refl (I) (t) (h : 0 ≤ e) : Near I t e t := fun _ _ _ _ => by simpa

lemma widen (h : Near I t e u) (hef : e ≤ f) : Near I t f u :=
  fun _ hi _ hj => (h _ hi _ hj).trans hef

lemma symm (h : Near I t e u) : Near I u e t :=
  fun _ hi _ hj => by rw [abs_sub_comm]; exact h _ hi _ hj

lemma trans (h : Near I t e u) (k : Near I u f v) : Near I t (e+f) v := by
  intro i hi j hj
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h _ hi _ hj), abs_le.mp (k _ hi _ hj)]

lemma restrict (h : Near J t e u) (ij : I ⊆ J) : Near I t e u :=
  fun _ hi _ hj => h _ (ij hi) _ (ij hj)

lemma lag (h : Near I t e u) (hr : A.r ∈ I) {i : ℕ} (hi : i ∈ I) :
    |A.lag u i - A.lag t i| ≤ e := by
  simpa [Pack.lag_eq] using h i hi _ hr

lemma score (h : Near I t e u) (g : A.Score I t m) (he : e ≤ m-m') : A.Score I u m' :=
  g.stable (fun _ hi => (h.lag g.root hi).trans he)

lemma mem_nhds (I) (t) (h : 0 < e) : {u | Near I t e u} ∈ nhds t := by
  change ∀ᶠ u in nhds t, Near I t e u
  unfold Near
  rw [Filter.eventually_all_finset]
  intro i hi
  rw [Filter.eventually_all_finset]
  intro j hj
  have c : ContinuousAt (fun u : Times => u i - u j) t := by fun_prop
  exact c (Metric.closedBall_mem_nhds _ h)

end Near

/-- Zone cut out by a predicate on times. -/
def zone (I : Finset ℕ) (P : Times → Prop) : Area where
  set := {F | I ⊆ F.face ∧ ∀ b ∈ F.mask, P b.t}
  downward := by
    rintro F G h ⟨i,p⟩
    exact ⟨i.trans h.1,fun _ hb => p _ (h.2 hb)⟩
  union := by
    intro F c l r
    refine ⟨l.1, fun b hb => ?_⟩
    have h := hb _ c.hi
    rw [c.split.top, lt_max_iff] at h
    exact h.elim (fun h => l.2 b ((Fan.mem_atLeaf hb c.hi).mpr h))
      (fun h => r.2 b ((Fan.mem_atLeaf hb c.hi).mpr h))

def ward (I : Finset ℕ) (t : Times) (e : ℝ) := zone I (Near I t e)

lemma ward_le : ward I t e ≤ Area.full I := fun _ h => h.1

lemma ward_mono (h : e ≤ f) : ward I t e ≤ ward I t f :=
  fun _ g => ⟨g.1,fun _ hb => (g.2 _ hb).widen h⟩

lemma ward_anti (ij : I ⊆ J) : ward J t e ≤ ward I t e :=
  fun _ g => ⟨ij.trans g.1,fun _ hb => (g.2 _ hb).restrict ij⟩

open Filter Topology

lemma ward_cover (I) (r : Times → ℝ) (hr : ∀ t, 0 < r t) :
    Area.full I ≤ ⨆ t, ward I t (r t) := by
  intro F h
  change I ⊆ F.face at h
  let K : Set Times := Set.univ.pi fun i => insert 0 (tsupport (F.win i).f)
  have c : IsCompact K := isCompact_univ_pi fun i => (F.win i).compact.insert _
  obtain ⟨S,_,cov⟩ := c.elim_nhds_subcover (fun t => {u | Near I t (r t / 2) u})
    (fun t _ => Near.mem_nhds _ _ (half_pos (hr t)))
  obtain ⟨d,hd,small⟩ : ∃ d > (0:ℝ), ∀ t ∈ S, d ≤ r t / 4 := by
    apply Eventually.exists (f := 𝓝[>] 0)
    exact Eventually.and self_mem_nhdsWithin ((eventually_all_finset S).mpr fun t _ =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by linarith [hr t])))
  refine (Area.mem_iSup _).mpr ⟨d,hd,fun G g s => ?_⟩
  have ig := h.trans g.1
  obtain hempty|⟨b,hb⟩ := Set.eq_empty_or_nonempty G.mask
  · exact ⟨0,ig,by simp [hempty]⟩
  let u i := if i ∈ F.face then b.t i - b.t F.root else 0
  have huk : u ∈ K := by
    intro i _
    unfold u; split
    · rename_i hi
      obtain rfl|ne := eq_or_ne i F.root
      · simp
      · exact Set.mem_insert_of_mem _ (subset_tsupport _
          (Fan.pos (g.2 hb) (Finset.mem_erase.mpr ⟨ne,hi⟩)).ne')
    · exact Set.mem_insert ..
  obtain ⟨t,ht,near⟩ := Set.mem_iUnion₂.mp (cov huk)
  change Near _ _ _ _ at near
  refine ⟨t,ig,fun x hx => (near.trans (f:=2*d) ?_).widen (by linarith [small t ht])⟩
  intro i hi j hj
  have e : u i - u j = b.t i - b.t j := by simp [u,h hi,h hj]
  rw [e]
  exact (s.lag hd hx hb (ig hi) (ig hj)).le

/-- Support of an area: the relative times where every neighborhood
holds an eligible non-vacant fan. -/
def Here (I : Finset ℕ) (t : Times) (U : Area) : Prop :=
  ∀ e > 0, ¬ ward I t e ⊓ U ≤ nullZone I

namespace Here

lemma up (h : Here I t U) (le : U ≤ V) : Here I t V :=
  fun e he k => h e he ((inf_le_inf_left _ le).trans k)

lemma not_null : ¬ Here I t (nullZone I) :=
  fun h => h 1 zero_lt_one inf_le_right

lemma witness (h : Here I t U) (he : 0 < e) :
    ∃ F ∈ U, ∃ b ∈ F.mask, Near I t e b.t := by
  by_contra! n
  exact h e he (fun _ h => ⟨h.1.1,Set.eq_empty_iff_forall_notMem.mpr
    fun b hb => n _ h.2 b hb (h.1.2 b hb)⟩)

lemma lag (h : Here I t U) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    {S : Set ℝ} (c : IsClosed S)
    (p : ∀ F ∈ U, ∀ b ∈ F.mask, b.t i - b.t j ∈ S) :
    t i - t j ∈ S := by
  rw [← c.closure_eq, Metric.mem_closure_iff]
  intro e he
  obtain ⟨F,hF,b,hb,n⟩ := h.witness (half_pos he)
  exact ⟨_,p _ hF b hb,(n.symm i hi j hj).trans_lt (half_lt_self he)⟩

lemma near (h : Here I t (ward I u e)) : Near I u e t :=
  fun i hi j hj => h.lag hi hj Metric.isClosed_closedBall (fun _ f _ hb =>
    f.2 _ hb i hi j hj)

lemma iSup {ι : Type} [Finite ι] {a : ι → Area}
    (h : Here I t (⨆ i, a i)) : ∃ i, Here I t (a i) := by
  by_contra! k
  have ev (i) : ∀ᶠ e in 𝓝[>] 0, ward I t e ⊓ a i ≤ nullZone I := by
    have := k i
    unfold Here at this
    push Not at this
    obtain ⟨d,hd,l⟩ := this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with e le
    exact (inf_le_inf_right _ (ward_mono le)).trans l
  obtain ⟨e,d,he⟩ := ((eventually_all.mpr ev).and
    (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin)).exists
  exact h e he (by rw [area_dist]; exact iSup_le d)

lemma sup (h : Here I t (U ⊔ V)) : Here I t U ∨ Here I t V := by
  have a : U ⊔ V = ⨆ b : Bool, cond b U V := by simp [iSup_bool_eq]
  rw [a] at h
  obtain ⟨_|_,k⟩ := h.iSup
  · exact .inr k
  · exact .inl k

end Here

variable {E : Point} {X : Sys E.R Area} {x : ambient X I}

def hush (X : Sys E.R Area) (I : Finset ℕ) (t : Times) (U : Area) :
    Submodule E.R (ambient X I) where
  carrier := {x | ∀ᶠ e in 𝓝[>] 0, x ∈ zeroOn X I (ward I t e ⊓ U)}
  zero_mem' := by rw [Set.mem_ofPred]; exact Eventually.of_forall (fun _ => Submodule.zero_mem _)
  add_mem' hx hy := by
    rw [Set.mem_ofPred] at *
    exact hx.mp (hy.mono (fun _ hy hx => Submodule.add_mem _ hx hy))
  smul_mem' a _ hx := by
    rw [Set.mem_ofPred] at *
    exact hx.mono (fun _ => Submodule.smul_mem _ a)

lemma mem_hush_eventually :
    x ∈ hush X I t U ↔ ∀ᶠ e in 𝓝[>] 0, x ∈ zeroOn X I (ward I t e ⊓ U) :=
  Iff.rfl

lemma mem_hush :
    x ∈ hush X I t U ↔ ∃ e > 0, x ∈ zeroOn X I (ward I t e ⊓ U) := by
  rw [mem_hush_eventually]
  refine ⟨fun h => (Eventually.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin) h).exists, ?_⟩
  rintro ⟨d,hd,h⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with e le
  exact zeroOn_down (inf_le_inf_right _ (ward_mono le)) h

lemma local_hush : zeroOn X I U ≤ hush X I t U :=
  fun _ hx => mem_hush.mpr ⟨1,zero_lt_one,zeroOn_down inf_le_right hx⟩

lemma hush_down (le : V ≤ U) : hush X I t U ≤ hush X I t V := by
  intro x hx
  rw [mem_hush_eventually] at hx ⊢
  exact hx.mono (fun _ h => zeroOn_down (inf_le_inf_left _ le) h)

lemma hush_rp (ij : I ⊆ J) (h : x ∈ hush X I t U) :
    rp X ij x ∈ hush X J t U := by
  rw [mem_hush_eventually] at h ⊢
  exact h.mono (fun _ h => zeroOn_down (inf_le_inf_right _ (ward_anti ij)) (zeroOn_rp ij h))

namespace Run

variable (c : Run X D)
include c

lemma hush_iSup {ι : Type} [Finite ι] {a : ι → Area} :
    x ∈ hush X I t (⨆ i, a i) ↔ ∀ i, x ∈ hush X I t (a i) := by
  simp_rw [mem_hush_eventually, area_dist,c.vanish_iSup,eventually_all]

lemma hush_sup :
    x ∈ hush X I t (U ⊔ V) ↔ x ∈ hush X I t U ∧ x ∈ hush X I t V := by
  simp_rw [mem_hush_eventually,inf_sup_left,c.vanish_sup,eventually_and]

lemma hush_here (h : Here I t U → x ∈ hush X I t U) :
    x ∈ hush X I t U := by
  by_cases k : Here I t U
  · exact h k
  unfold Here at k
  push Not at k
  obtain ⟨e,he,le⟩ := k
  exact mem_hush.mpr ⟨e,he,zeroOn_down le c.vanish_null⟩

lemma vanish_here (h : ∀ t, Here I t U → x ∈ hush X I t U) :
    x ∈ zeroOn X I U := by
  choose r hr g using fun t => mem_hush.mp (c.hush_here (h t))
  let V := U ⊓ Area.full I
  have : x ∈ zeroOn X I V := c.vanish_glue (inf_le_right.trans (ward_cover I r hr))
    (fun t => zeroOn_down (le_inf inf_le_right (inf_le_left.trans inf_le_left)) (g t))
  exact mem_zeroOn.mpr ((zeroOn_iff inf_le_right).mp this)

lemma vanish_near (h : ∀ u, Here I u U → Near I t e u → x ∈ hush X I u U) :
    x ∈ zeroOn X I (ward I t e ⊓ U) :=
  c.vanish_here fun u k =>
    hush_down inf_le_right (h u (k.up inf_le_right) (k.up inf_le_left).near)

/-- Solve an ambient condition germ-by-germ. -/
lemma solve_local (l : Loose X I U) (R : Times → ambient X I → Prop)
    (exactly : ∀ t, Here I t U → ∀ a b, R t b →
      (R t a ↔ a - b ∈ hush X I t U))
    (loc : ∀ t, Here I t U → ∃ e > 0, ∃ p, ∀ u, Here I u U → Near I t e u → R u p) :
    ∃ x, ∀ t, Here I t U → R t x := by
  have extension (t) : ∃ e > 0, ∃ p, ∀ u, Here I u U → Near I t e u → R u p := by
    by_cases k : Here I t U
    · exact loc t k
    unfold Here at k
    push Not at k
    obtain ⟨d,hd,le⟩ := k
    refine ⟨_,half_pos hd,0, fun u h n => (h _ (half_pos hd) ?_).elim⟩
    refine (inf_le_inf_right _ ?_).trans le
    exact fun _ g => ⟨g.1, fun _ hb => (n.trans (g.2 _ hb)).widen (by linarith)⟩
  choose r hr p g using extension
  let a t := ward I t (r t) ⊓ U
  have cover : U ≤ ⨆ t, a t := by
    simp_rw [a, inf_comm _ U]
    exact area_cover (l.le.trans (ward_cover I r hr))
  obtain ⟨x,h⟩ := c.sew l (fun _ => inf_le_right) cover p (by
    intro u v
    have le : a u ⊓ a v ≤ U := inf_le_left.trans inf_le_right
    refine c.vanish_here fun t k => ?_
    have kt := k.up le
    have gu := g u t kt (k.up (inf_le_left.trans inf_le_left)).near
    have gv := g v t kt (k.up (inf_le_right.trans inf_le_left)).near
    exact hush_down le ((exactly t kt _ _ gv).mp gu))
  exact ⟨x, fun t k => (exactly t k _ _ (g t t k (.refl _ _ (hr t).le))).mpr
    (mem_hush.mpr ⟨_,hr t,h t⟩)⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
