module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Depth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Periodic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Witt
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Fixed

/-!
# Disk and its graded pieces

A disk is the image of the appropriate deep cell in the field-valued points.
The gr calculation gives the expected Frobenius descent and Lang surjectivity.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Family

open La Depth

lemma depth_base_sep (B : Base) : B.X.IsSeparated := by
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from B.π]
  infer_instance

lemma depth_sep (p : ℕ) [Fact p.Prime] : (Line.B p).X.IsSeparated :=
  depth_base_sep _

attribute [local instance] depth_sep

variable {p : ℕ} [Fact p.Prime] {I : Type} (f : Family (Line.win p))
  (b : f.A.TanBasis I)
  {R D : Type} [Field R] [Field D]
  (P : ProbeEnd p R)

lemma along_inj : Injective (f.along P) :=
  (f.aU.pt P.comm).symm.injective.comp
    (agp_injective invU_inj f.N.G (show P.s.map (invU R) = _ from rfl))

lemma slack_spec [Finite I] (v : Bool) : f.BothGaps b v (f.slack b v) :=
  Classical.epsilon_spec
    (((f.grid b (ar p v)).eventually_gap).and ((f.grid b (geo p v)).eventually_gap)).exists

def Signal (c j : ℕ) (x : f.A.pt (Sp.pt P.r)) (z : I → R) : Prop :=
  ∃ y w, (f.grid b P).Hits c j y w ∧ f.along P y = x ∧ Grid.residue w = z

lemma signal_iff {c j x} : (∃ z, f.Signal b P c j x z) ↔ x ∈ f.disk b P c j :=
  ⟨fun ⟨_,_,_,h,e,_⟩ => ⟨_,h.mem,e⟩,fun ⟨_,⟨_,h⟩,e⟩ => ⟨_,_,_,h,e,rfl⟩⟩

variable {f b P} {c j : ℕ}

lemma disk_complete (gap : (f.grid b P).Gap c) (hj : 3*c < j) :
    Complete (f.disk b P c) j :=
  (gap.complete hj).map _ (f.along_inj P)

lemma between_disk (x : f.N.G.pt P.s) :
    f.along P x ∈ f.disk b P c j ↔ x ∈ (f.grid b P).cell c j := by
  exact AddSubgroup.mem_map_iff_mem (f.along_inj P)

lemma disk_bij (gap : (f.grid b P).Gap c) (hj : 3*c < j)
    (n : ℕ) (hn : (n : R) ≠ 0) :
    Set.BijOn (fun x : f.A.pt (Sp.pt P.r) => n • x) (f.disk b P c j) (f.disk b P c j) := by
  obtain ⟨_,hi,hs⟩ := gap.cell_bij hj n hn
  refine ⟨fun _ h => nsmul_mem h _, ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg _ (hi hx hy (f.along_inj _ (by simpa using e)))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact ⟨_,⟨_,hy,rfl⟩,(map_nsmul ..).symm⟩

lemma signal_surj (gap : (f.grid b P).Gap c) (hj : 3*c < j) (z : I → R) :
    ∃ x, f.Signal b P c j x z := by
  obtain ⟨y,h⟩ := gap.exists_hit (by omega : c < j) (PowerSeries.C ∘ z)
  exact ⟨_,_,_,h,rfl,funext fun _ => PowerSeries.constantCoeff_C _⟩

namespace Signal

variable {x x' : f.A.pt (Sp.pt P.r)} {z z' : I → R}

lemma mem (h : f.Signal b P c j x z) : x ∈ f.disk b P c j :=
  (signal_iff ..).mp ⟨_,h⟩

lemma sub (h : f.Signal b P c j x z) (h' : f.Signal b P c j x' z') :
    f.Signal b P c j (x-x') (z-z') := by
  obtain ⟨_,_,h,rfl,rfl⟩ := h
  obtain ⟨_,_,h',rfl,rfl⟩ := h'
  exact ⟨_, _, h.sub h', map_sub .., funext fun _ => map_sub ..⟩

lemma map {P' : ProbeEnd p D} {g : R →+* D}
    (h : f.Signal b P c j x z) (e : P.Maps P' g) :
    f.Signal b P' c j (f.A.map _ e.pt x) (g ∘ z) := by
  obtain ⟨_,_,h,rfl,rfl⟩ := h
  exact ⟨_,_,f.hits_map b e h,f.along_map e _, funext fun _ => MvPowerSeries.constantCoeff_map _ _⟩

lemma next (gap : (f.grid b P).Gap c) (hj : 3*c < j)
    (h : f.Signal b P c j x z) :
    x ∈ f.disk b P c (j+1) ↔ z = 0 := by
  obtain ⟨_,_,h,rfl,rfl⟩ := h
  exact (between_disk _).trans (gap.next hj h)

lemma unique (gap : (f.grid b P).Gap c) (hj : 3*c < j)
    (h : f.Signal b P c j x z) (h' : f.Signal b P c j x z') :
    z = z' :=
  sub_eq_zero.mp ((next gap hj (h.sub h')).mp (by simp))

end Signal

variable {v : Bool}

lemma fixed_geo_map (x : f.A.pt (Sp.pt (ar p v).r)) :
    f.φdisk v (f.A.map _ (maps_geo p v).pt x) =
      f.A.map _ (maps_geo p v).pt x := by
  rw [φdisk,AGp.map_map]
  apply DFunLike.congr_fun; apply AGp.map_congr
  ext; simp [coeff_Lmap,φk_ck]

lemma disk_fixed (gap : f.BothGaps b v c) (hj : 3*c < j)
    {y} (hy : y ∈ f.disk b (geo p v) c j) (hy' : f.φdisk v y = y) :
    ∃ x ∈ f.disk b (ar p v) c j, f.A.map _ (maps_geo p v).pt x = y := by
  refine (disk_complete gap.1 hj).onto_subgroup (disk_complete gap.2 hj) _
    (fun _ _ _ h => f.disk_map b (maps_geo p v) h)
    ((f.φdisk v).eqLocus (.id _)) fixed_geo_map ?_ y hy' hy
  intro n hn x hx' hx
  obtain ⟨z,hz⟩ := (signal_iff ..).mpr hx
  have hz' := hz.map (geo_φ p v)
  rw [show f.A.map _ (geo_φ p v).pt x = x from hx'] at hz'
  have fixed := hz'.unique gap.2 (hj.trans_le hn) hz
  choose z' eq using fun i => (fixed_φk p _).mp (congrFun fixed i)
  obtain ⟨w,hw⟩ := signal_surj gap.1 (hj.trans_le hn) z'
  exact ⟨w,hw.mem,((hz.sub (hw.map (maps_geo p v))).next gap.2 (hj.trans_le hn)).mpr
    (sub_eq_zero.mpr (funext eq).symm)⟩

lemma Signal.φiter {x z} (h : f.Signal b (geo p v) c j x z) (d : ℕ) :
    f.Signal b (geo p v) c j ((f.φdisk v)^[d] x) ((φk p)^[d] ∘ z) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [iterate_succ_apply', iterate_succ']
    exact ih.map (geo_φ p v)

lemma disk_lang (gap : (f.grid b (geo p v)).Gap c) (hj : 3*c < j)
    (d : ℕ) (hd : 0 < d) :
    ∀ y ∈ f.disk b (geo p v) c j,
    ∃ x ∈ f.disk b (geo p v) c j, x - (f.φdisk v)^[d] x = y := by
  let a : _ →+ _ := .mk' ((f.φdisk v)^[d]) (iterate_map_add _ _)
  let e := disk_complete gap hj
  refine e.onto e (AddMonoidHom.id _ - a) ?_ ?_
  · intro n hn x hx
    obtain ⟨z,hz⟩ := (signal_iff ..).mpr hx
    exact (hz.sub (hz.φiter d)).mem
  · intro n hn x hx
    obtain ⟨z,hz⟩ := (signal_iff ..).mpr hx
    choose z' h using fun i => lang_φk p d hd (z i)
    obtain ⟨y,hy⟩ := signal_surj gap (hj.trans_le hn) z'
    refine ⟨y,hy.mem,?_⟩
    exact ((hz.sub (hy.sub (hy.φiter d))).next gap (hj.trans_le hn)).mpr
      (sub_eq_zero.mpr (funext h).symm)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
