module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained

/-!
# Global interpolation operators

A valid interpolation palette on a marker admits, for each center, a
projection ("piece") onto the joint kernel of the other conditions,
along the kernel of the chosen one. This follows by sweeping orders and
lifting the splitting. These operators satisfy all interpolation identities,
verified on global sections at each finite test (`perform`).

Tighter estimates use further arc sweeps and uniqueness. Preservation of
foreign (other pencil slot) jets follows the same way.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory
open P2 SharedCat P3 Jets Marker

namespace P3.Jets.Stage

variable {C : Type*} [Category* C] [Abelian C]
  {T : Stage C} {f : T.Action} {A B X Y : Job}

theorem Factors.congr (h : T.Factors f A B)
    (a : T.kernel A = T.kernel X) (b : T.kernel B = T.kernel Y) :
    T.Factors f X Y where
  disjoint := by rw [← a, ← b]; exact h.disjoint
  hit z := a ▸ h.hit z
  miss z := b ▸ h.miss z

theorem Split.congr {d} (h : T.Split A B d)
    (a : T.kernel A = T.kernel X) (b : T.kernel B = T.kernel Y) :
    T.Split X Y d where
  nonneg := h.nonneg
  disjoint := by rw [← a, ← b]; exact h.disjoint
  cover p := (h.cover p).trans (sup_le_sup ((T.kernel_le_iff ..).mp a.le _)
    ((T.kernel_le_iff ..).mp b.le _))

variable (T)

theorem kernel_nil (u) : T.kernel (Table.nil.job u) = ⊤ := by
  ext; simp [Table.job, mem_kernel_family]

theorem kernel_one (u c d) : T.kernel ((Table.one u c d).job u) = T.van (u.index c) d := by
  ext; simp [Table.job, mem_kernel_family]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem kernel_band (u I) :
    T.kernel ((Table.band u I).job u) =
      T.van (u.index 0) I.fst ⊓ T.van (u.flip.index 0) (u.aperture-I.snd) := by
  ext
  rw [Table.job, mem_kernel_family, Bool.forall_bool]
  rfl

theorem band_head (u : Ori) (s : ℝ) :
    T.kernel ((Table.band u (u.head s)).job u) =
      T.van (u.flip.index 0) (u.aperture-u.clip s) := by simp [kernel_band]

variable {α : Type} [Fintype α]

theorem mem_panel (u I) (b : α → Qbar) (e) (z) :
    z ∈ T.kernel ((Table.panel u I b e).job u) ↔
      z ∈ T.kernel ((Table.band u I).job u) ∧ ∀ j, z ∈ T.van (u.index (b j)) (e j) := by
  rw [Table.job, mem_kernel_family, Sum.forall, Table.job, mem_kernel_family]
  rfl

theorem mem_rest (P : Palette Qbar α) (u i z) :
    z ∈ T.kernel ((P.rest u i).job u) ↔
      z ∈ T.kernel ((Table.band u P.band).job u) ∧
        ∀ j ≠ i, z ∈ T.van (u.index (P.center j)) (P.order j) := by
  rw [Palette.rest, mem_panel]
  congr! 1
  constructor
  · intro h j hj; simpa [Palette.others,hj] using h j
  · intro h j
    by_cases hj : j = i
    · simp [Palette.others,hj]
    · simpa [Palette.others,hj] using h j hj

end P3.Jets.Stage

namespace P3.Jets.Theatre.Trained

universe v u'
variable {C : Type u'} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  {K : ProCompletion C} {T : Theatre K} {w : Factorial}
variable (t : T.Trained w)
include t

theorem van_end (u : Ori) (c) : T.van (u.index c) u.aperture = ⊥ := by
  rw [← Stage.kernel_one]
  exact t.table_bot _ _ (by simp [Table.one]) (fun _ _ _ _ _ => Subsingleton.elim ..)

theorem van_clip (u : Ori) (c) (s) :
    T.van (u.index c) (u.clip s) = T.van (u.index c) s := by
  rcases le_total s 0 with h|h
  · rw [Ori.clip, max_eq_left (min_le_of_right_le h)]
    exact le_antisymm (T.van_anti _ h) (by simp)
  rcases le_total s u.aperture with k|k
  · rw [u.clip_eq h k]
  rw [Ori.clip, min_eq_left k, max_eq_right u.aperture_pos.le]
  exact le_antisymm (by rw [t.van_end]; exact bot_le) (T.van_anti _ k)

theorem van_clip' (u : Ori) (s) :
    T.van (u.flip.index 0) (u.aperture-u.clip s) =
    T.van (u.flip.index 0) (u.aperture-s) := by
  have e : u.aperture-u.clip s = u.flip.clip (u.aperture-s) := by
    have := u.aperture_pos
    simp only [Ori.clip,Ori.aperture_flip]
    grind
  rw [e, t.van_clip]

variable {α : Type} [Fintype α] {P : Palette Qbar α} {u : Ori}

theorem joint (h : P.Valid u) :
    T.kernel ((Table.panel u P.band P.center P.order).job u) = ⊥ := by
  apply t.table_bot
  · rw [Fintype.sum_sum_type,Fintype.sum_bool]
    change _ ≤ u.aperture-P.band.snd + P.band.fst + ∑ i, P.order i
    rw [h.total,NonemptyInterval.length]
    exact le_of_eq (by ring)
  have ne (i) (hc : P.band.fst ≠ 0) : u.point (P.center i) ≠ u.point 0 :=
    u.point_injective.ne ((h.head_or_nonzero i).resolve_left hc)
  rintro ((_|_)|i) hi ((_|_)|j) hj e
  · rfl
  · exact (u.point_ne _ e).elim
  · exact (ne j hi e.symm).elim
  · exact (u.point_ne _ e.symm).elim
  · rfl
  · exact (u.point_ne _ e.symm).elim
  · exact (ne i hj e).elim
  · exact (u.point_ne _ e).elim
  · rw [h.inj (u.point_injective e)]

theorem apart (h : P.Valid u) (i) :
    Disjoint (T.kernel ((P.rest u i).job u)) (T.van (u.index (P.center i)) (P.order i)) := by
  rw [disjoint_iff, ← t.joint h]
  ext z
  rw [Submodule.mem_inf, Stage.mem_rest, Stage.mem_panel]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,fun j => ?_⟩
    by_cases e : j = i
    · exact e ▸ c
    · exact b j e
  · rintro ⟨a,b⟩
    exact ⟨⟨a,fun j _ => b j⟩,b i⟩

end P3.Jets.Theatre.Trained

namespace P2.Realization.GlobalImpl
open Classical Log

def ok (u : Ori) (t : Qbar) (I : NonemptyInterval ℝ) :=
  I ≤ u.span ∧ (I.fst = 0 ∨ t ≠ 0)

def monoP (t : Qbar) (I : NonemptyInterval ℝ) : Palette Qbar Unit :=
  ⟨I, fun _ => t, fun _ => I.length⟩

theorem mono_valid {u t I} (h : ok u t I) : (monoP t I).Valid u :=
  ⟨h.1, Function.injective_of_subsingleton _, fun _ => h.2, fun _ => I.length_nonneg,
    by simp [monoP]⟩

theorem head_ok (u t s) : ok u t (u.head s) := ⟨u.head_le s,.inl rfl⟩

theorem mono_kernel {C : Type*} [Category* C] [Abelian C] (T : Stage C) (u t I) :
    T.kernel (((monoP t I).rest u ()).job u) = T.kernel ((Table.band u I).job u) := by
  ext z
  rw [Stage.mem_rest]
  exact ⟨And.left, fun h => ⟨h, fun _ ne => (ne rfl).elim⟩⟩

variable (R : Realization) [R.World] (x : ℝ)
variable {α : Type} [Fintype α] {P : Palette Qbar α} {u : Ori}

public theorem tiny_split (u : Ori) (c : Qbar) (s : ℝ) (D) (m : ℕ) [NeZero m] :
    (R.theatreWith D x m).Split {(u.flip.index 0,u.aperture-s)} {(u.index c,s)} (u.tiny c) := by
  have t := R.trainedWith D x m
  have h := t.apart (mono_valid (head_ok u c s)) ()
  rw [mono_kernel, Stage.band_head] at h
  change Disjoint _ ((R.theatreWith D x m).van (u.index c) (u.head s).length) at h
  rw [Ori.length_head, ← Stage.kernel_one] at h
  exact (t.split (Arc.tiny c (u.clip_nonneg s) (u.clip_le s)) rfl h).congr
    (((R.theatreWith D x m).toStage.kernel_one u.flip _ _).trans (t.van_clip' u s))
    (t.van_clip u c s)

variable (u P)

/-- Projection meeting one interpolation condition and annihilating the rest. -/
def piece (i : α) : R.Operator x :=
  R.jetSplit x ((P.rest u i).job u) {(u.index (P.center i),P.order i)}

def repl (t : Qbar) (I : NonemptyInterval ℝ) : R.Operator x :=
  if ok u t I then piece R x (monoP t I) u () else 0

public noncomputable def raw : Ops Qbar (R.Operator x) where
  proj v I := repl R x v 0 (v.head I.snd) - repl R x v 0 (v.head I.fst)
  repl := repl R x

variable {u P}

theorem piece_split (h : P.Valid u) (i) :
    R.JetSplit x ((P.rest u i).job u) {(u.index (P.center i),P.order i)} (P.fee u) :=
  fun m _ =>
    let t := R.trained x m
    t.split (h.arc i) rfl (t.apart h i)

theorem piece_factors (h : P.Valid u) (i) :
    R.JetFactors x (piece R x P u i)
      ((P.rest u i).job u) {(u.index (P.center i),P.order i)} :=
  (piece_split R x h i).factors

variable {t : Qbar} {I : NonemptyInterval ℝ}

theorem repl_good (h : ok u t I) :
    (raw R x).repl u t I = piece R x (monoP t I) u () :=
  _root_.ite_eq_left h

theorem repl_bad (h : ¬ok u t I) : (raw R x).repl u t I = 0 := _root_.ite_eq_right h

theorem repl_factors (h : ok u t I) :
    R.JetFactors x ((raw R x).repl u t I)
      ((Table.band u I).job u) {(u.index t,I.length)} := by
  rw [repl_good R x h]
  exact fun m _ => (piece_factors R x (mono_valid h) () m).congr (mono_kernel ..) rfl

public theorem tay_factors (u t s) :
    R.JetFactors x ((raw R x).tay u t s)
      {(u.flip.index 0,u.aperture-s)} {(u.index t,s)} := by
  intro m hm
  apply (repl_factors R x (head_ok u t s) m).congr
  · rw [Stage.band_head, Stage.kernel_singleton]
    exact (R.trained x m).van_clip' u s
  · rw [Ori.length_head]
    exact (R.trained x m).van_clip u t s

public theorem repl_fresh (m : ℕ) [NeZero m] (u t I) (j : JetIndex)
    (hf : j.1.P.Fit) (hne : u.marker.slot ≠ j.1) (s : ℝ) :
    ∀ y ∈ (R.stage x m).van j s, R.perform x m ((raw R x).repl u t I) y ∈
      (R.stage x m).van j s := by
  by_cases h : ok u t I
  · rw [repl_good R x h]
    intro y hy
    obtain ⟨p,z,hz⟩ := (R.stage x m).W.exists_emb y
    have hp := ((R.stage x m).W.mem_span y p).mpr ⟨z,hz⟩
    obtain ⟨b,hb,ha,-,he⟩ := (R.trained x m).sweep_union_extra
      ((mono_valid h).arc ()) ⟨j,hf,hne⟩ s (by rw [Stage.kernel_nil]; trivial) hp hy
    rw [((piece_factors R x (mono_valid h) () m).eq_iff y b).mpr ⟨hb,ha⟩]
    exact he
  · rw [repl_bad R x h,map_zero]
    simp

/-! ## Identities -/

local notation "T" m:max => R.stage x m
local notation:max "φ" m:max => R.perform x m
local notation "O" => raw R x

variable {R x} {f g : R.Operator x} {A B A' B' : Job}

theorem right_mul (hf : R.JetFactors x f A B) (hg : R.JetFactors x g A' B')
    (h : ∀ m [NeZero m], (T m).kernel A' ≤ (T m).kernel A) :
    f * g = g := by
  apply R.perform_ext x
  intro m _
  rw [map_mul]
  exact LinearMap.ext fun y => ((hf m).fixed _).mpr (h m ((hg m).hit y))

theorem left_mul (hf : R.JetFactors x f A B) (hg : R.JetFactors x g A' B')
    (h : ∀ m [NeZero m], (T m).kernel B' ≤ (T m).kernel B) :
    f * g = f := by
  apply R.perform_ext x
  intro m _
  rw [map_mul]
  apply LinearMap.ext
  intro y
  rw [Module.End.mul_apply, eq_comm, ← sub_eq_zero, ← map_sub]
  exact ((hf m).zero _).mpr (h m ((hg m).miss y))

variable (R x)

theorem proj_eq (u I) :
    (O).proj u I = (O).tay u 0 I.snd - (O).tay u 0 I.fst := rfl

theorem proj_hit (m : ℕ) [NeZero m] (u I y) :
    φ m ((O).proj u I) y ∈ (T m).kernel ((Table.band u I).job u) := by
  rw [proj_eq, map_sub, LinearMap.sub_apply, Stage.kernel_band, Submodule.mem_inf]
  have hi := tay_factors R x u 0 I.snd m
  have lo := tay_factors R x u 0 I.fst m
  constructor
  · rw [← sub_sub_sub_cancel_left _ _ y]
    exact Submodule.sub_mem _ (lo.miss y) ((T m).van_anti _ I.fst_le_snd (hi.miss y))
  · exact Submodule.sub_mem _ (hi.hit y)
      ((T m).van_anti _ (sub_le_sub_left I.fst_le_snd _) (lo.hit y))

theorem proj_fixes (m : ℕ) [NeZero m] {u I y}
    (h : y ∈ (T m).kernel ((Table.band u I).job u)) :
    φ m ((O).proj u I) y = y := by
  rw [Stage.kernel_band, Submodule.mem_inf] at h
  rw [proj_eq, map_sub, LinearMap.sub_apply,
    ((tay_factors R x u 0 I.snd m).fixed y).mpr h.2,
    ((tay_factors R x u 0 I.fst m).zero y).mpr h.1, sub_zero]

theorem proj_piece (h : P.Valid u) (i) : (O).proj u P.band * piece R x P u i = piece R x P u i := by
  apply R.perform_ext x
  intro m _
  rw [map_mul]
  exact LinearMap.ext fun y =>
    proj_fixes R x m (((T m).mem_rest ..).mp ((piece_factors R x h i m).hit y)).1

theorem tay_zero (u t) : (O).tay u t 0 = 0 := by
  apply R.perform_ext x
  intro m _
  rw [map_zero]
  exact LinearMap.ext fun y =>
    ((tay_factors R x u t 0 m).zero y).mpr (by simp)

theorem tay_flip (u : Ori) (s) :
    (O).tay u.flip 0 (u.aperture-s) = 1 - (O).tay u 0 s := by
  apply R.perform_ext x
  intro m _
  rw [map_sub,map_one]
  have hf := tay_factors R x u 0 s m
  have hg := tay_factors R x u.flip 0 (u.aperture-s) m
  rw [Ori.aperture_flip, sub_sub_cancel, Ori.flip_flip] at hg
  apply LinearMap.ext
  intro y
  rw [LinearMap.sub_apply, Module.End.one_apply, hg.eq_iff, sub_sub_cancel]
  exact ⟨hf.miss y,hf.hit y⟩

theorem repl_comm {u v : Ori} (hne : u.marker ≠ v.marker) (t s I J) :
    Commute ((O).repl u t I) ((O).repl v s J) := by
  by_cases h : ok u t I
  · apply R.perform_ext x
    intro m _
    rw [map_mul,map_mul]
    have hs := Marker.slot_injective.ne hne.symm
    have h1 (c r) := repl_fresh R x m v s J (u.index c) Pencil.line_fit hs r
    apply (repl_factors R x h m).commute _ _ (h1 _ _)
    rw [Stage.kernel_band]
    rintro y ⟨ha,hb⟩
    exact ⟨h1 _ _ _ ha, repl_fresh R x m v s J (u.flip.index _) Pencil.line_fit hs _ y hb⟩
  · rw [repl_bad R x h]
    exact Commute.zero_left _

theorem repl_flip {u : Ori} {t I} (hi : I ≤ u.span) (ht : t ≠ 0) :
    (O).repl u.flip t⁻¹ (u.flipI I) = (O).repl u t I := by
  have h := repl_factors R x (show ok u.flip t⁻¹ (u.flipI I) from
    ⟨(u.flipI_le I).mpr hi, .inr (inv_ne_zero ht)⟩)
  rw [u.index_flip ht, u.length_flipI] at h
  symm
  apply (repl_factors R x ⟨hi,.inr ht⟩).unique
  intro m _
  apply (h m).congr _ rfl
  simp [Stage.kernel_band, Ori.flip_flip, inf_comm]

theorem laws : (O).Laws (· ≠ 0) where
  proj_eq := proj_eq R x
  proj_span u := by
    apply R.perform_ext x
    intro m _
    rw [map_one]
    exact LinearMap.ext fun _ => proj_fixes R x m (by simp [Stage.kernel_band])
  proj_flip u I := by
    rw [proj_eq, proj_eq R x u, Ori.snd_flipI, Ori.fst_flipI, tay_flip, tay_flip,
      sub_sub_sub_cancel_left]
  tay_zero u d := by
    rw [proj_eq, Ori.fst_head, tay_zero, sub_zero, Ori.snd_head, Ops.tay, Ops.tay]
    simp [Ori.head]
  tay_absorb u c {_ _} h := left_mul (tay_factors R x u c _) (tay_factors R x u c _)
    (fun m _ => (T m).van_anti _ h)
  proj_repl hi ht := by
    rw [repl_good R x ⟨hi,ht⟩]
    exact proj_piece R x (mono_valid ⟨hi,ht⟩) ()
  repl_proj hi ht := by
    apply R.perform_ext x
    intro m _
    rw [map_mul]
    exact LinearMap.ext fun y => ((repl_factors R x ⟨hi,ht⟩ m).fixed _).mpr (proj_hit R x m _ _ y)
  repl_tay hi ht :=
    left_mul (repl_factors R x ⟨hi,ht⟩) (tay_factors R x _ _ _) (fun _ _ => le_rfl)
  tay_repl hi ht :=
    left_mul (tay_factors R x _ _ _) (repl_factors R x ⟨hi,ht⟩) (fun _ _ => le_rfl)
  repl_flip := repl_flip R x
  tay_absorb' u c {_ _} h := right_mul (tay_factors R x u c _) (tay_factors R x u c _)
    (fun m _ => (T m).van_anti _ (sub_le_sub_left h _))
  repl_comm := repl_comm R x

theorem interp (h : P.Valid u) : P.Interpolates O u (piece R x P u) where
  proj_mul := proj_piece R x h
  tay_mul i := left_mul (tay_factors R x _ _ _) (piece_factors R x h i) (fun _ _ => le_rfl)
  mul_tay i := left_mul (piece_factors R x h i) (tay_factors R x _ _ _) (fun _ _ => le_rfl)
  tay_mul_ne {i j} ne := by
    apply R.perform_ext x
    intro m _
    rw [map_mul,map_zero]
    apply LinearMap.ext
    intro y
    have hit := (piece_factors R x h j m).hit y
    rw [Stage.mem_rest] at hit
    exact ((tay_factors R x u (P.center i) (P.order i) m).zero _).mpr (hit.2 i ne)
  sum_mul_proj := by
    apply R.perform_ext x
    intro m _
    rw [map_mul,map_sum]
    apply LinearMap.ext
    intro z
    rw [Module.End.mul_apply,LinearMap.sum_apply, eq_comm, ← sub_eq_zero]
    let y := φ m ((O).proj u P.band) z
    let a := fun i => φ m (piece R x P u i) y
    have hit (i) := ((T m).mem_rest ..).mp ((piece_factors R x h i m).hit y)
    change y - ∑ i, a i = 0
    rw [← Submodule.mem_bot (R := FM.R (R.TestCat 2)), ← (R.trained x m).joint h,
      Stage.mem_panel]
    refine ⟨Submodule.sub_mem _ (proj_hit R x m _ _ z) (Submodule.sum_mem _ (fun i _ => (hit i).1)),
      fun i => ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub]
    exact Submodule.sub_mem _ ((piece_factors R x h i m).miss y)
      (Submodule.sum_mem _ (fun j hj => (hit j).2 i (Finset.mem_erase.mp hj).1.symm))

/-! ## Estimates -/

theorem tiny (u t s) : ((O).tay u t s).Admits (u.tiny t) :=
  (R.perform_allows_iff ..).mp
    (fun m _ => (tay_factors R x u t s m).allows (tiny_split R x u t s .base m))

theorem tiny_zero (u s) : ((O).tay u 0 s).Admits 0 := by simpa using tiny R x u 0 s

theorem basic (u t s) : ((O).tay u t s).Admits (u.basic t) :=
  (tiny R x u t s).mono (u.tiny_le_basic t)

theorem proj (u I) : ((O).proj u I).Admits 0 :=
  (tiny_zero R x u _).sub (tiny_zero R x u _)

theorem sharp {J} (hI : I ≤ u.span) (hJ : J ≤ u.span) (ht : t ≠ 0) :
    ((O).repl u t J * (O).proj u I).Admits (u.sharp t I J) := by
  apply (R.perform_allows_iff ..).mp
  intro m _ p z hz
  have hp := (R.perform_allows_iff ..).mpr (proj R x u I) m p z hz
  rw [add_zero] at hp
  obtain ⟨y,hy,he,hw⟩ := (R.trained x m).sweep_union
    (Arc.sharp hI hJ ht) (proj_hit R x m u I z) hp
  rw [map_mul,Module.End.mul_apply, ((repl_factors R x ⟨hJ,.inr ht⟩ m).eq_iff _ y).mpr ⟨hy,he⟩]
  simpa only [sub_sub_cancel] using hw

theorem save (u : Ori) (t s : Qbar) (e d : ℝ) :
    ((O).tay u t e * (1 - (O).tay u s d)).Admits
      (u.basic t + u.basic s - (u.clip d - u.clip e)⁺ • saving t s) := by
  have ad : (1 - (O).tay u s d).Admits (u.basic s) :=
    (Motion.Admits.one.mono (u.basic_nonneg s)).sub (basic R x u s d)
  rcases le_total (u.clip d-u.clip e) 0 with l|l
  · rw [posPart_eq_zero.mpr l, zero_smul, sub_zero]
    exact (basic R x u t e).mul ad
  rw [posPart_eq_self.mpr l]
  apply (R.perform_allows_iff ..).mp
  intro m _ p z hz
  have hp := (R.perform_allows_iff ..).mpr ad m p z hz
  rw [map_sub,map_one,LinearMap.sub_apply,Module.End.one_apply] at hp
  obtain ⟨y,hy,he,hw⟩ := (R.trained x m).sweep_union
    (Arc.save (I := .one u s (u.clip d)) (t := t) (s := s)
      (u.clip_le d) (u.clip_nonneg e) (u.clip_le e) (fun _ _ {_} _ h => h ()))
    (by
      rw [Stage.kernel_one, (R.trained x m).van_clip]
      exact (tay_factors R x u s d m).miss z)
    hp
  rw [(R.trained x m).van_clip] at he
  change y ∈ (T m).kernel ((Table.one u.flip _ _).job u.flip) at hy
  rw [Stage.kernel_one, (R.trained x m).van_clip'] at hy
  rw [map_mul,map_sub,map_one,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
    ((tay_factors R x u t e m).eq_iff _ y).mpr ⟨hy,he⟩]
  apply (T m).W.span_mono _ hw
  rw [add_sub_assoc, ← sub_smul, sub_sub_sub_cancel_left,
    ← neg_sub (u.clip d) (u.clip e), neg_smul, ← add_sub_assoc]
  rw [← add_assoc, add_assoc p, add_comm (u.basic s), ← sub_eq_add_neg]
  gcongr
  exact u.tiny_le_basic t

theorem costs : Costs O Motion.Admits where
  laws := laws R x
  full := by intro _ _ _ _ h; exact ⟨_, interp R x h⟩
  term_admits {α} _ {P u} h p hp i := by
    rw [← (interp R x h).eq_term]
    exact (piece_split R x h i).admits.mono
      (smul_le_smul_of_nonneg_left (add_le_add_right ((P.cost_le_iff _).mpr hp) _)
        (mul_nonneg (by norm_num) u.aperture_pos.le))
  proj_admits := proj R x
  sharp_admits {u I J t p} hI hJ ht hp :=
    (sharp R x hI hJ ht).mono ((u.sharp_le_iff ..).mpr hp)
  tay_admits := basic R x
  tiny_admits := tiny R x
  saving_admits := save R x
  repl_of_invalid := repl_bad R x

theorem repl_some (u t I) :
    ∃ A B, R.JetFactors x ((O).repl u t I) A B := by
  by_cases h : ok u t I
  · exact ⟨_,_,repl_factors R x h⟩
  rw [repl_bad R x h, ← tay_zero R x u t]
  exact ⟨_,_,tay_factors R x u t _⟩

public theorem estimates : R.GlobalEstimates (raw R) where
  costs := costs R
  tidy_proj {ι} b x u I := by
    have aux (s : ι → ℝ) :
        TidyMotion R.plot b (fun i => (raw R (x i)).tay (u i) 0 (s i)) :=
      JetFactors.tidy (fun _ => tay_factors R _ _ _ _) (by simpa using WidthOK.zero b)
        (fun _ => tiny_zero R _ _ _)
    exact (aux (fun i => (I i).snd)).sub (aux (fun i => (I i).fst))
  tidy_term_mul hv j hg d hd ha := by
    simp_rw [← (interp R _ (hv _)).eq_term] at ha ⊢
    exact R.jetLift.tidy (fun i => piece_factors R _ (hv i) _) hg hd ha
  tidy_repl_mul {ι b x u t J g} hg d hd ha := by
    choose A B h using fun i => repl_some R (x i) (u i) (t i) (J i)
    exact R.jetLift.tidy h hg hd ha

end P2.Realization.GlobalImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
