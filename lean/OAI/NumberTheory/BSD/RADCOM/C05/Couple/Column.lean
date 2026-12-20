module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Paths
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Kernel

/-!
# Column errors

Under orthogonal fullness. Vary the width in one kind. The other kind
has fixed anchor point and a fixed target point Q. Column sections are
sections on either of these two faces. We test agreement via transport
over points in a cofinal family M of first-kind points.

At each width A in the first kind, and each of its points F, let the
*error* cut be the peer discrepancies at F for pairs of column
sections agreeing on M.

These error cuts are compatible with refinement and wall multiplication.
Their lengths are bounded by the deficit in sections for the empty face.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L R : Slot k}
  {F G H P Q : Face} {A B : HMat ℕ} {c d : Bool}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {x : C.El} {m : ℝ}

section
local notation "D" => L.shape.part c
local notation "D'" => L.shape.part (!c)
local notation "I₀" => Shape.I (L.shape.part c)
local notation "I₁" => Shape.I (L.shape.part (!c))
local notation "Y₀" => L.axis (!c)

public structure Shape.Rich (s : Shape k) (M : Face → Prop) : Prop where
  point {F : Face} : M F → s.Point F
  large {A : HMat ℕ} : s.Valid false A → ∃ F, M F ∧ A ≤ F.cost

variable (W L c Q)

/-- Properties of error cuts interface. -/
public structure Grid.ColumnErrors [C.Length] (M : Face → Prop) (E : HMat ℕ → Face → C.Cut) :
    Prop where
  le {A : HMat ℕ} {F : Face} :
    (D).Valid false A → (D).Point F → E A F ≤ (W.X (F ∪ Q) (A+I₁)).full
  len {A : HMat ℕ} {F : Face} :
    (D).Valid false A → (D).Point F →
    OAI.NumberTheory.HeckeWeil.AR.len (E A F) + W.vol L.shape ∅ (A+I₁) ≤ W.massAt L * (D).cap ∅ A
  res {A : HMat ℕ} {F G : Face} :
    (D).Valid false A → (D).Point F → (D).Point G → G.Refines F →
    (W.res (F ∪ Q) (G ∪ Q) (A+I₁)).map (E A F) = E A G
  wall {A : HMat ℕ} {F : Face} {p : Wall ℤ} :
    (D).Valid false A → (D).Point F → (D).Step false p →
    (W.d (F ∪ Q) p (A+I₁)).map (E A F) ≤ E (A + p.wt) F
  seed {x : C.El} {F : Face} :
    (∀ ⦃G⦄, M G → W.path L c (G ∪ Q) x = W.path L (!c) (G ∪ Q) x) →
    (D).Point F →
    W.path L c (F ∪ Q) x - W.path L (!c) (F ∪ Q) x ∈ E I₀ F

end

/-! ## Testing pairs via two families of arrows -/

structure Compare (C : Sheet) (ι : Type*) where
  X : C.Ob
  Y : C.Ob
  f : ι → C.Arr
  g : ι → C.Arr

namespace Compare

variable {ι : Type*} (t : Compare C ι) (M : ι → Prop)

def delta (i : ι) : C.Arr :=
  (t.f i ⊚ t.X.fst t.Y) - (t.g i ⊚ t.X.snd t.Y)

def Parallel (i : ι) : Prop := (t.f i).tgt = (t.g i).tgt

theorem delta_apply {i} (p : t.Parallel i) (z) :
    t.delta i z = t.f i (t.X.fst t.Y z) - t.g i (t.X.snd t.Y z) := by
  rw [delta, Arr.sub_apply]
  · rfl
  · exact ⟨rfl,p⟩

def Agree (x y : C.El) : Prop :=
  ∀ ⦃i⦄, M i → t.f i x = t.g i y

variable [Ambient C]

def pair : C.Cut :=
  meets (t.X ⊞ t.Y).full (fun i : {i // M i} => (t.delta i).ker)

def err (i : ι) : C.Cut :=
  (t.delta i).map (t.pair M)

variable {M} (p : ∀ ⦃i⦄, M i → t.Parallel i) {i : ι}
include p

theorem mem_pair {z} :
    z ∈ t.pair M ↔ z ∈ (t.X ⊞ t.Y).full ∧ t.Agree M (t.X.fst t.Y z) (t.X.snd t.Y z) := by
  rw [pair, Ob.mem_meets_of_honest, Subtype.forall]
  refine and_congr_right (fun hz => forall_congr' (fun i => forall_congr' (fun hi => ?_)))
  rw [Arr.mem_ker, t.delta_apply (p hi), sub_eq_zero, and_iff_right]
  exact hz

theorem zip {y} (hx : x ∈ t.X.full) (hy : y ∈ t.Y.full) (h : t.Agree M x y) :
    t.X.zip t.Y x y ∈ t.pair M := by
  rw [t.mem_pair p, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, Ob.id_apply hy]
  exact ⟨Ob.zip_mem ..,h⟩

theorem mem_err (hi : t.Parallel i) {z} :
    z ∈ t.err M i ↔
      ∃ x ∈ t.X.full, ∃ y ∈ t.Y.full, t.Agree M x y ∧ t.f i x - t.g i y = z := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨_,Ob.fst_mem ..,_,Ob.snd_mem ..,((t.mem_pair p).mp h).2,(t.delta_apply hi _).symm⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact ⟨_, t.zip p hx hy h, by
      rw [t.delta_apply hi, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, Ob.id_apply hy]⟩

theorem bound (hi : t.Parallel i)
    (large : ∃ j, M j ∧ (t.g j).src = t.Y ∧ (t.g j).Mono)
    (U : C.Cut)
    (ag : ∀ x ∈ U, x ∈ t.X.full ∧ ∃ y ∈ t.Y.full, t.Agree M x y ∧ t.f i x = t.g i y) :
    len (t.err M i) + len U ≤ t.X.rk := by
  have on : t.pair M ≤ (t.X ⊞ t.Y).full := meets_le_self ..
  have inj : t.pair M ⊓ (t.X.fst t.Y).ker = ⊥ := by
    obtain ⟨j,jm,s,m⟩ := large
    apply bot_unique
    rintro z ⟨hz,hk⟩
    have fst := (Arr.mem_ker.mp hk).2
    have eq := ((t.mem_pair p).mp hz).2 jm
    rw [fst, map_zero] at eq
    have snd : t.X.snd t.Y z = 0 := Arr.mono_iff.mp m (by rw [s]; exact Ob.snd_mem ..) eq.symm
    rw [← Ob.unzip (on hz), fst, snd]
    simp [Ob.zip]
  have le : U ≤ (t.X.fst t.Y).map (t.pair M ⊓ (t.delta i).ker) := by
    intro x hx
    obtain ⟨xm, y, ym, h, e⟩ := ag x hx
    refine ⟨_, ⟨t.zip p xm ym h, Arr.mem_ker.mpr ⟨on (t.zip p xm ym h), ?_⟩⟩, ?_⟩
    · rw [t.delta_apply hi, Ob.fst_zip, Ob.snd_zip, Ob.id_apply xm, Ob.id_apply ym, e]
      exact sub_self _
    · rw [Ob.fst_zip, Ob.id_apply xm]
  calc
    _ ≤ len (t.err M i) + len (t.pair M ⊓ (t.delta i).ker) :=
      add_le_add le_rfl ((len_mono le).trans (Arr.len_map_le ..))
    _ = len (t.pair M) := (t.delta i).len_map_add on
    _ ≤ t.X.rk := by
      rw [← (t.X.fst t.Y).len_map_add on, inj, Cut.len_bot, add_zero]
      exact len_mono ((t.X.fst t.Y).map_le_full _)

end Compare

/-! ## Comparing columns -/

namespace Grid

local notation "D" => L.shape.part c
local notation "D'" => L.shape.part (!c)
local notation "I₀" => Shape.I (L.shape.part c)
local notation "I₁" => Shape.I (L.shape.part (!c))
local notation "Y₀" => L.axis (!c)
local notation "V" => W.sections L.shape

variable (W L Q c)

def column (Dtot : HMat ℕ) : Compare C Face where
  X := (V).X Y₀ Dtot
  Y := (V).X Q Dtot
  f F := W.trip L F (F ∪ Y₀) (F ∪ Q) Dtot ⊚ (V).res Y₀ (F ∪ Y₀) Dtot
  g F := (V).res Q (F ∪ Q) Dtot

variable {W L Q c}

local notation "t" => W.column L Q c

variable [Ambient C] [T.Laws] [SectionsTheory]

variable {p : Wall ℤ}

theorem IsGrid.d_res_node (g : W.IsGrid L.shape false m) (hf : L.shape.IsFace F)
    (hp : L.shape.Node P) (r : P.Refines F)
    (ha : L.shape.Valid false A) (hs : L.shape.Step false p) :
    W.d P p A ⊚ (V).res F P A = (V).res F P (A+p.wt) ⊚ (V).d F p A := by
  rw [← W.sections_d hp]
  exact (g.sections_regular.res_d hf hp.face r ha hs).symm

namespace Barred

variable [HMat.RegionTheory] (g : W.Barred L)
include g

theorem d_trip (r : L.Ride F P Q A) (s : L.Ride F P Q (A+p.wt)) (hs : L.shape.Step false p) :
    W.d Q p A ⊚ W.trip L F P Q A = W.trip L F P Q (A+p.wt) ⊚ W.d P p A := by
  refine g.port_test r.toPort (g.trip_on r).src ((g.wall r.point.node).on r.valid hs).src ?_
  rw [Arr.comp_assoc, g.trip_port r.toPort r.target.face r.refines',
    g.d_res_node r.face r.target.node r.refines' r.valid hs, Arr.comp_assoc,
    g.d_res_node r.face r.point.node r.refines r.valid hs, ← Arr.comp_assoc,
    g.trip_port s.toPort s.target.face s.refines']

variable (q : (L.shape.part (!c)).Point Q)
include q

omit [T.Laws] [SectionsTheory] in
theorem bar_ride (ha : (D).Valid false A) (hf : (D).Point F) :
    L.Ride F (F ∪ Y₀) (F ∪ Q) (A+I₁) :=
  ⟨g.ind.bar_port hf ha, hf.parts q, .of_subset Finset.subset_union_left⟩

theorem column_on (ha : (D).Valid false A) (hf : (D).Point F) :
    ( (t (A+I₁)).f F :ₒ (t (A+I₁)).X ⟶ W.X (F ∪ Q) (A+I₁) ) ∧
    ( (t (A+I₁)).g F :ₒ (t (A+I₁)).Y ⟶ W.X (F ∪ Q) (A+I₁) ) := by
  have r := g.bar_ride q ha hf
  exact ⟨(g.trip_on r).comp (g.res_node (g.ind.axis_port _).face r.point.node
      (.of_subset Finset.subset_union_right) r.valid),
    g.res_node (q.face.mono_fits (Shape.part_fits ..)) r.target.node
      (.of_subset Finset.subset_union_right) r.valid⟩

theorem column_par (ha : (D).Valid false A) (hf : (D).Point F) :
    (t (A+I₁)).Parallel F :=
  (g.column_on q ha hf).1.tgt.trans (g.column_on q ha hf).2.tgt.symm

theorem column_res (ha : (D).Valid false A) (hf : (D).Point F)
    (hg : (D).Point G) (h : G.Refines F) :
    let a := t (A+I₁)
    let u := W.res (F ∪ Q) (G ∪ Q) (A+I₁)
    u ⊚ a.f F = a.f G ∧ u ⊚ a.g F = a.g G := by
  have r := g.bar_ride q ha hf
  have s := g.bar_ride q ha hg
  simp only [column]
  constructor
  · rw [← Arr.comp_assoc, g.res_trip r.toPort r.target.node r.refines'
      s.toPort s.target.node s.refines' h (h.union (.refl _)) (h.union (.refl _)),
      Arr.comp_assoc, (g.isLimit (g.ind.axis_port _).face r.valid).res
        ⟨r.point.node, .of_subset Finset.subset_union_right⟩
        ⟨s.point.node, .of_subset Finset.subset_union_right⟩ (h.union (.refl _))]
  · exact (g.isLimit (q.face.mono_fits (Shape.part_fits ..)) r.valid).res
      ⟨r.target.node, .of_subset Finset.subset_union_right⟩
      ⟨s.target.node, .of_subset Finset.subset_union_right⟩ (h.union (.refl _))

theorem column_d (ha : (D).Valid false A) (hf : (D).Point F) (hs : (D).Step false p) :
    let a := t (A+I₁)
    let b := t (A + p.wt + I₁)
    let u := W.d (F ∪ Q) p (A+I₁)
    b.f F ⊚ (V).d Y₀ p (A+I₁) = u ⊚ a.f F ∧
    b.g F ⊚ (V).d Q p (A+I₁) = u ⊚ a.g F := by
  have r := g.bar_ride q ha hf
  have s := g.bar_ride q (ha.add hs.valid_wt) hf
  have hs' := hs.mono_fits (L.shape.part_fits c)
  simp only [column]
  rw [add_right_comm A p.wt] at s ⊢
  constructor
  · rw [Arr.comp_assoc,
      ← g.d_res_node (g.ind.axis_port _).face r.point.node
        (.of_subset Finset.subset_union_right) r.valid hs',
      ← Arr.comp_assoc, ← g.d_trip r s hs', Arr.comp_assoc]
  · exact (g.d_res_node (q.face.mono_fits (Shape.part_fits ..)) r.target.node
      (.of_subset Finset.subset_union_right) r.valid hs').symm

theorem column_ev (ha : (D).Valid false A) (hf : (D).Point F) (x) :
    (t (A+I₁)).f F ((V).res ∅ Y₀ (A+I₁) x) =
      (t (A+I₁)).g F ((V).res ∅ Q (A+I₁) x) := by
  have r := g.bar_ride q ha hf
  simp only [column]
  rw [← Arr.comp_apply, ← Arr.comp_apply, Arr.comp_assoc,
    g.sections_regular.res_trans L.shape.face_empty (g.ind.axis_port _).face r.point.face
      (Face.refines_empty _) (.of_subset Finset.subset_union_right) r.valid,
    g.sections_regular.res_trans L.shape.face_empty (q.face.mono_fits (Shape.part_fits ..))
      r.target.face (Face.refines_empty _) (.of_subset Finset.subset_union_right) r.valid,
    g.trip_res r.toPort r.target.face r.refines' L.shape.face_empty (Face.refines_empty _)]

theorem column_seed (x : C.El) :
    ∃ y ∈ (t (I₀+I₁)).X.full, ∃ z ∈ (t (I₀+I₁)).Y.full,
      ∀ ⦃F⦄, (D).Point F →
        (t (I₀+I₁)).f F y = W.path L c (F ∪ Q) x ∧
        (t (I₀+I₁)).g F z = W.path L (!c) (F ∪ Q) x := by
  have e : I₀ + I₁ = L.width := by rw [← Shape.I_add, Shape.part_add_part_not]
  rw [e]
  have u := g.ind.axis_port (!c)
  have v := g.ind.bar_port q ((D').valid_self _)
  rw [Bool.not_not, add_comm, e] at v
  have in_port {F P} (p : L.Port F P L.width) (x) :
      ((V).res F P L.width).inv x ∈ ((V).X F L.width).full := by
    rw [← (g.port_on p).src, ← Arr.tgt_inv]
    exact Arr.apply_mem ..
  refine ⟨_, in_port u x, _, in_port v (W.trip L (L.axis c) L.anchor (Q ∪ L.axis c) L.width x), ?_⟩
  intro F hf
  rw [path, path]
  unfold Slot.via
  rw [Bool.not_not, hf.face.parts_left q.face, hf.face.parts_right q.face]
  exact ⟨rfl,rfl⟩

variable {M : Face → Prop}

theorem column_bound (rich : (D).Rich M) (ha : (D).Valid false A) (hf : (D).Point F) :
    len ((t (A+I₁)).err M F) + W.vol L.shape ∅ (A+I₁) ≤
      W.massAt L * (D).cap ∅ A := by
  obtain ⟨P,pm,hp⟩ := rich.large ha
  have big : (D).Large ∅ P A :=
    ⟨rich.point pm, Finset.empty_subset _, .of_le hp⟩
  have base := g.ind.axis_port (!c)
  have hb := (D').valid_self false
  have hab := ha.add_parts hb
  have big₀ := big.parts (g.ind.axis_critical _).large
  have big₁ := big.parts (q.critical hb).large
  rw [Finset.empty_union] at big₀ big₁
  have on := g.sections_regular.res_on L.shape.face_empty base.face
    (Face.refines_empty _) hab
  have mono := g.res_mono_sub big₀ hab base.face
    (Face.refines_empty _) (.of_subset Finset.subset_union_right)
  have rk : (t (A+I₁)).X.rk = W.massAt L * (D).cap ∅ A := by
    change W.vol L.shape Y₀ (A+I₁) = _
    rw [g.full base.face base.ortho hab]
    have e := (D).face_empty.cap_parts (g.ind.axis_point _).face ha hb
    rw [Finset.empty_union, ← (g.ind.axis_critical _).cap_eq,
      (D').cap_empty_self, mul_one] at e
    rw [e]
  rw [← rk, vol, ← on.src, ← mono.len_eq, ← Arr.len_im]
  apply Compare.bound _ (fun _ hm => g.column_par q ha (rich.point hm)) (g.column_par q ha hf)
    ⟨P, pm, (g.column_on q ha (rich.point pm)).2.src, g.res_mono big₁ hab⟩
  rintro _ ⟨x, -, rfl⟩
  exact ⟨on.apply_mem _,
    _, (g.sections_regular.res_on L.shape.face_empty (q.face.mono_fits (Shape.part_fits ..))
      (Face.refines_empty _) hab).apply_mem x,
    fun _ hm => g.column_ev q ha (rich.point hm) x, g.column_ev q ha hf x⟩

public theorem exists_column (rich : (D).Rich M) :
    ∃ E, W.ColumnErrors L Q c M E := by
  refine ⟨fun A => (t (A+I₁)).err M, ?_⟩
  have mem := fun {A F} (ha : (D).Valid false A) (hf : (D).Point F) {x} =>
    (t (A+I₁)).mem_err (M := M) (fun _ hm => g.column_par q ha (rich.point hm))
      (g.column_par q ha hf) (z := x)
  refine ⟨?_, g.column_bound q rich, ?_, ?_, ?_⟩
  · intro A F ha hf x hx
    obtain ⟨_, -, _, -, -, rfl⟩ := (mem ha hf).mp hx
    exact Cut.sub_mem _ ((g.column_on q ha hf).1.apply_mem _) ((g.column_on q ha hf).2.apply_mem _)
  · intro A F G ha hf hg r
    obtain ⟨e₁,e₂⟩ := g.column_res q ha hf hg r
    apply Cut.ext
    intro z
    rw [Arr.mem_map, mem ha hg]
    constructor
    · rintro ⟨_,h,rfl⟩
      obtain ⟨x,hx,y,hy,a,rfl⟩ := (mem ha hf).mp h
      exact ⟨x,hx,y,hy,a, by rw [map_sub, ← Arr.comp_apply, ← Arr.comp_apply, e₁,e₂]⟩
    · rintro ⟨x,hx,y,hy,a,rfl⟩
      exact ⟨_,(mem ha hf).mpr ⟨x,hx,y,hy,a,rfl⟩, by
        rw [map_sub, ← Arr.comp_apply, ← Arr.comp_apply, e₁,e₂]⟩
  · intro A F p ha hf hs
    have dmem {G} (hg : L.shape.IsFace G) (x) :
        (V).d G p (A+I₁) x ∈ ((V).X G (A+p.wt+I₁)).full := by
      rw [add_right_comm A p.wt]
      exact ((g.sections_regular.wall hg).on (ha.add_parts ((D').valid_self _))
        (hs.mono_fits (Shape.part_fits ..))).apply_mem x
    rintro _ ⟨_,h,rfl⟩
    obtain ⟨x,-,y,-,a,rfl⟩ := (mem ha hf).mp h
    refine (mem (ha.add hs.valid_wt) hf).mpr
      ⟨_, dmem (g.ind.axis_port _).face x, _, dmem (q.face.mono_fits (Shape.part_fits ..)) y, ?_, ?_⟩
    · intro G hm
      obtain ⟨e₁,e₂⟩ := g.column_d q ha (rich.point hm) hs
      rw [← Arr.comp_apply, ← Arr.comp_apply, e₁,e₂, Arr.comp_apply, Arr.comp_apply, a hm]
    · obtain ⟨e₁,e₂⟩ := g.column_d q ha hf hs
      rw [← Arr.comp_apply, ← Arr.comp_apply, e₁,e₂, Arr.comp_apply, Arr.comp_apply, map_sub]
  · intro x F h hf
    obtain ⟨y,hy,z,hz,e⟩ := g.column_seed q x
    refine (mem ((D).valid_self _) hf).mpr ⟨y,hy,z,hz, ?_, by rw [(e hf).1,(e hf).2]⟩
    intro G hm
    obtain ⟨e₁,e₂⟩ := e (rich.point hm)
    rw [e₁,e₂,h hm]

end Barred
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
