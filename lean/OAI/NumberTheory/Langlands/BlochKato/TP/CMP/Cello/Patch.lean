module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Full

/-!
# Patching ambient representatives using the area lattice
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function

variable {E : Point} {X : Sys E.R Area} {I J : Finset ℕ}
  {U V : Area} {x : ambient X I} {ι : Type}

/-- Vanishing on an area (clipped to full). -/
def zeroOn (X : Sys E.R Area) (I : Finset ℕ) (U : Area) : Submodule E.R (ambient X I) :=
  LinearMap.ker (X.res (inf_le_right (a:=U) (b:=Area.full I)))

lemma mem_zeroOn :
    x ∈ zeroOn X I U ↔ X.res (inf_le_right (a:=U)) x = 0 := Iff.rfl

lemma zeroOn_down (h : V ≤ U) : zeroOn X I U ≤ zeroOn X I V := by
  intro x hx
  rw [mem_zeroOn] at hx ⊢
  rw [← X.res_res (inf_le_inf_right _ h) inf_le_right, hx, map_zero]

lemma zeroOn_iff (h : U ≤ Area.full I) :
    x ∈ zeroOn X I U ↔ X.res h x = 0 := by
  rw [mem_zeroOn]
  constructor
  · intro hx
    rw [← X.res_res (le_inf le_rfl h) inf_le_right,hx,map_zero]
  · intro hx
    rw [← X.res_res inf_le_left h,hx,map_zero]

lemma zeroOn_eq {y : ambient X I} (h : U ≤ Area.full I) :
    x - y ∈ zeroOn X I U ↔ X.res h x = X.res h y := by
  rw [zeroOn_iff h, map_sub, sub_eq_zero]

lemma zeroOn_rp_iff (ij : I ⊆ J) :
    rp X ij x ∈ zeroOn X J U ↔ x ∈ zeroOn X I (U ⊓ Area.full J) := by
  rw [mem_zeroOn,zeroOn_iff (inf_le_right.trans (Area.full_anti ij)),rp,X.res_res]

lemma zeroOn_rp (ij : I ⊆ J) (hx : x ∈ zeroOn X I U) :
    rp X ij x ∈ zeroOn X J U :=
  (zeroOn_rp_iff ij).mpr (zeroOn_down inf_le_left hx)

lemma area_dist {ι : Sort*} (A : Area) (B : ι → Area) :
    A ⊓ (⨆ i, B i) = ⨆ i, A ⊓ B i := by
  refine le_antisymm ?_ (iSup_le fun i => inf_le_inf_left _ (le_iSup B i))
  intro F h
  obtain ⟨e,he,hb⟩ := (Area.mem_iSup _).mp h.2
  refine (Area.mem_iSup _).mpr ⟨e,he,fun G hg gs => ?_⟩
  obtain ⟨i,hi⟩ := hb G hg gs
  exact ⟨i,A.downward hg h.1,hi⟩

lemma area_cover {A : Area} {B : ι → Area} (h : A ≤ ⨆ i, B i) :
    A ≤ ⨆ i, A ⊓ B i :=
  (le_inf le_rfl h).trans (area_dist _ _).le

/-- All sections extend to ambient representatives. -/
structure Loose (X : Sys E.R Area) (I : Finset ℕ) (U : Area) : Prop where
  le : U ≤ Area.full I
  lift : Surjective (X.res le)

lemma Loose.full : Loose X I (Area.full I) :=
  ⟨le_rfl, fun x => ⟨x,X.res_self x⟩⟩

namespace Run

variable {D : Deck} (c : Run X D)
include c

lemma vanish_glue {A : ι → Area} (cover : U ≤ ⨆ i, A i)
    (h : ∀ i, x ∈ zeroOn X I (U ⊓ A i)) : x ∈ zeroOn X I U := by
  rw [mem_zeroOn]
  let B (i : ι) := (U ⊓ Area.full I) ⊓ A i
  refine c.sheaf.unique (B:=B) (fun _ => inf_le_left)
    (area_cover (inf_le_left.trans cover)) _ _ (fun i => ?_)
  rw [X.res_res,map_zero]
  exact (zeroOn_iff (U:=B i) (inf_le_left.trans inf_le_right)).mp
    (zeroOn_down (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (h i))

lemma vanish_iSup {A : ι → Area} :
    x ∈ zeroOn X I (⨆ i, A i) ↔ ∀ i, x ∈ zeroOn X I (A i) :=
  ⟨fun h i => zeroOn_down (le_iSup A i) h,fun h =>
    c.vanish_glue le_rfl (fun i => zeroOn_down inf_le_right (h i))⟩

lemma sew (l : Loose X I U) {A : ι → Area}
    (le : ∀ i, A i ≤ U) (cover : U ≤ ⨆ i, A i)
    (p : ι → ambient X I)
    (agree : ∀ i j, p i - p j ∈ zeroOn X I (A i ⊓ A j)) :
    ∃ x, ∀ i, x - p i ∈ zeroOn X I (A i) := by
  let s i := (le i).trans l.le
  obtain ⟨y,hy⟩ := c.sheaf.glue le cover (fun i => X.res (s i) (p i)) (by
    intro i j
    rw [X.res_res,X.res_res]
    exact (zeroOn_eq _).mp (agree i j))
  obtain ⟨x,rfl⟩ := l.lift y
  exact ⟨x, fun i => (zeroOn_eq (s i)).mpr (by simpa using hy i)⟩

lemma vanish_sup :
    x ∈ zeroOn X I (U ⊔ V) ↔ x ∈ zeroOn X I U ∧ x ∈ zeroOn X I V := by
  simpa [iSup_bool_eq,sup_comm] using c.vanish_iSup (x:=x) (A:=fun b : Bool => cond b V U)

lemma pair_glue (z : X.val U) (w : X.val V)
    (h : X.res (inf_le_left (b:=V)) z = X.res inf_le_right w) :
    ∃ y : X.val (U ⊔ V), X.res le_sup_left y = z ∧ X.res le_sup_right y = w := by
  let A : Bool → Area := fun b => cond b V U
  have le : ∀ i, A i ≤ U ⊔ V := by rintro (_|_); exact le_sup_left; exact le_sup_right
  have cover : U ⊔ V ≤ ⨆ i, A i := sup_le (le_iSup A false) (le_iSup A true)
  let p : ∀ i, X.val (A i) := fun | false => z | true => w
  obtain ⟨y,hy⟩ := c.sheaf.glue le cover p (by
    rintro (_|_) (_|_)
    · rfl
    · exact h
    · have vu : V ⊓ U ≤ U ⊓ V := (inf_comm ..).le
      simpa using! congrArg (X.res vu) h.symm
    · rfl)
  exact ⟨y,hy false,hy true⟩

lemma pair_unique (y z : X.val (U ⊔ V))
    (hu : X.res le_sup_left y = X.res le_sup_left z)
    (hv : X.res le_sup_right y = X.res le_sup_right z) :
    y = z := by
  let A : Bool → Area := fun b => cond b V U
  have le : ∀ i, A i ≤ U ⊔ V := by rintro (_|_); exact le_sup_left; exact le_sup_right
  exact c.sheaf.unique le (sup_le (le_iSup A false) (le_iSup A true)) y z (by
    rintro (_|_); exact hu; exact hv)

/-- Binary gluing at ambient level. -/
lemma pair (l : Loose X I (U ⊔ V))
    {x y : ambient X I} (h : x - y ∈ zeroOn X I (U ⊓ V)) :
    ∃ z, z - x ∈ zeroOn X I U ∧ z - y ∈ zeroOn X I V := by
  have u := le_sup_left.trans l.le
  have v := le_sup_right.trans l.le
  obtain ⟨a,ha,hb⟩ := c.pair_glue (X.res u x) (X.res v y) (by
    rw [X.res_res,X.res_res]; exact (zeroOn_eq _).mp h)
  obtain ⟨z,rfl⟩ := l.lift a
  rw [X.res_res] at ha hb
  exact ⟨z,(zeroOn_eq u).mpr ha,(zeroOn_eq v).mpr hb⟩

lemma back_loose (l : Loose X I (U ⊔ V)) (k : Loose X I (U ⊓ V)) :
    Loose X I U := by
  have u := le_sup_left.trans l.le
  have v := le_sup_right.trans l.le
  refine ⟨u,fun z => ?_⟩
  obtain ⟨x,hx⟩ := k.lift (X.res inf_le_left z)
  obtain ⟨a,ha,_⟩ := c.pair_glue z (X.res v x) (by rw [X.res_res,hx])
  obtain ⟨y,rfl⟩ := l.lift a
  rw [X.res_res] at ha
  exact ⟨y,ha⟩

lemma sup_loose (l : Loose X I U) (k : Loose X I V)
    (ext : ∀ x ∈ zeroOn X I (U ⊓ V),
      ∃ y ∈ zeroOn X I V, y - x ∈ zeroOn X I U) :
    Loose X I (U ⊔ V) := by
  refine ⟨sup_le l.le k.le,fun z => ?_⟩
  obtain ⟨u,hu⟩ := l.lift (X.res le_sup_left z)
  obtain ⟨v,hv⟩ := k.lift (X.res le_sup_right z)
  obtain ⟨y,hy,e⟩ := ext (u-v) (by
    rw [zeroOn_eq (inf_le_left.trans l.le),← X.res_res inf_le_left l.le,
      ← X.res_res inf_le_right k.le,hu,hv,X.res_res,X.res_res])
  refine ⟨y+v,c.pair_unique _ _ ?_ ?_⟩
  · rw [X.res_res,← hu,← zeroOn_eq l.le]
    rw [add_sub_assoc, ← neg_sub u, ← sub_eq_add_neg]; exact e
  · rw [X.res_res,← hv,← zeroOn_eq k.le,add_sub_cancel_right]
    exact hy

lemma loose_fan {r : ℕ} (hr : r ∈ I) (w : Windows) :
    Loose X I (fan hr w).area :=
  ⟨Fan.area_le_full.mpr le_rfl,c.sample_surj (fan hr w)⟩

end Run

variable {r : ℕ} {hr : r ∈ I} {w : Windows} {S : Scope X}

lemma Scope.ky_top_zero :
    S.ky hr w ⊤ = zeroOn X I (fan hr w).area := by
  ext
  rw [zeroOn_iff (Fan.area_le_full.mpr (show I ⊆ (fan hr w).face from le_rfl))]
  exact Scope.mem_ky_top

/-- Smallest area in a face used for the grid: fans with empty mask. -/
def nullZone (I : Finset ℕ) : Area where
  set := {F | I ⊆ F.face ∧ F.mask = ∅}
  downward := by
    rintro F G h ⟨i,e⟩
    exact ⟨i.trans h.1,Set.eq_empty_of_subset_empty (h.2.trans e.le)⟩
  union := by
    intro F c l r
    have hr : c.r ≤ c.l := ⟨by rfl,(show c.r.mask ⊆ ∅ from r.2.le).trans (Set.empty_subset _)⟩
    exact ⟨l.1, Set.eq_empty_of_subset_empty ((c.top le_rfl hr).2.trans l.2.le)⟩

lemma null_face : nullZone I ≤ Area.full I := fun _ h => h.1

lemma null_anti (ij : I ⊆ J) : nullZone J ≤ nullZone I :=
  fun _ h => ⟨ij.trans h.1,h.2⟩

lemma null_fan : nullZone I ≤ (fan hr w).area :=
  fun _ h => ⟨h.1,h.2.le.trans (Set.empty_subset _)⟩

lemma area_cover_short (U : Area) {h : ℝ} (hp : 0 < h) :
    U ≤ ⨆ f : {F : Fan // F ∈ U ∧ F.Short h}, f.val.area :=
  fun _ ht => (Area.mem_iSup _).mpr ⟨h,hp,fun F hf hs =>
    ⟨⟨F,U.downward hf ht,hs⟩, show F ≤ F from le_rfl⟩⟩

namespace Run

variable {D : Deck} (c : Run X D)
include c

lemma pos : 0 < c.a.h := by
  have := c.span
  unfold scale at this
  linarith [Free.T_ge]

lemma null_unique : Subsingleton (X.val (nullZone I)) where
  allEq x y := c.sheaf.unique (fun f => Fan.area_le.mpr f.property.1)
    (area_cover_short _ c.pos) x y (fun f =>
      (c.clear.vacant f.val f.property.2 f.property.1.2).allEq ..)

lemma null_loose : Loose X I (nullZone I) :=
  ⟨null_face,fun _ => ⟨0,c.null_unique.allEq ..⟩⟩

lemma vanish_null : x ∈ zeroOn X I (nullZone I) :=
  (zeroOn_iff null_face).mpr (c.null_unique.allEq ..)

lemma compact_zeroOn (I : Finset ℕ) (hi : I.Nonempty) (U : Area) :
    E.Compact (zeroOn X I U : Set (ambient X I)) := by
  let V := U ⊓ Area.full I
  let A := {F : Fan // F ∈ V ∧ F.Short c.a.h}
  have le (f : A) : f.val.area ≤ V := Fan.area_le.mpr f.property.1
  have eq : zeroOn X I U = ⨅ f : A, zeroOn X I f.val.area := by
    refine le_antisymm (le_iInf fun f => zeroOn_down ((le f).trans inf_le_left))
      (fun x hx => ?_)
    rw [Submodule.mem_iInf] at hx
    have hz : x ∈ zeroOn X I V := c.vanish_glue (area_cover_short _ c.pos)
      (fun f => zeroOn_down inf_le_right (hx f))
    exact mem_zeroOn.mpr ((zeroOn_iff inf_le_right).mp hz)
  rw [eq]
  refine (c.stone I hi).iInf (fun f => ?_)
  have l := (le f).trans inf_le_right
  have e : zeroOn X I f.val.area = LinearMap.ker (X.res l) :=
    Submodule.ext (fun _ => zeroOn_iff l)
  rw [e]
  exact (c.stone I hi).ker (c.clear.stone _ f.property.2) _

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
