module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Perm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Reiso

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Permuting axes, archimedean action

Compatible with the action on integral rectangles.
-/

namespace BSD.Probe.Stone.Sym
open Privacy RAb

variable {P : Probe.{0}} {B : P.Stone} (s t : B.Sym) {p q r A D : B.Privacy} {U V : P.C}

def Ract : B.RL U ≃+ B.RL (s.relabel.obj U) where
  toFun x := x.comp (s.homeo U).symm
  invFun x := x.comp (s.homeo U)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl

lemma Ract_apply (x : B.RL U) (u) : s.Ract x u = x ((s.homeo U).symm u) := rfl

@[simp] lemma Ract_homeo (x : B.RL U) (u) : s.Ract x (s.homeo U u) = x u := by
  simp [Ract_apply]

lemma mul_Ract (x : B.RL U) : (s * t).Ract x = s.Ract (t.Ract x) := rfl

lemma Ract_smul (k : ℝ) (x : B.RL U) : s.Ract (k • x) = k • (s.Ract x) := rfl

lemma Ract_toRL (x : B.L U ℤ) : s.Ract (B.toRL x) = B.toRL (s.act x) := rfl

lemma Ract_pull (a : V ⟶ U) (x : B.RL U) :
    s.Ract (B.Rpull a x) = B.Rpull (s.relabel.map a) (s.Ract x) := by
  ext u
  obtain ⟨u,rfl⟩ := (s.homeo V).surjective u
  simp [← natural]

namespace Maps
variable {s t} (h : s.Maps p q)

include h in
lemma read_Ract (x : B.RL U) : q.RRead (s.Ract x) ↔ p.RRead x := by
  unfold RRead
  rw [← (s.homeo U).forall_congr_right]
  apply forall_congr'
  intro u
  rw [← (s.homeo U).forall_congr_right]
  simp [h.agree]

def Rhom : p.WR ⟶ s.relabel.pull.obj q.WR :=
  p.Rkernel.desc
    { app := fun (x : B.RL _) => q.Rcls (s.Ract x)
      natural := fun a (x : B.RL _) => by
        rw [Relabel.pull_res,res_Rcls,← Ract_pull]
        rfl
      app_add := fun (x y : B.RL _) => by rw [map_add,map_add] }
    (fun _ _ hx => ((h.read_Ract _).mpr hx).Rcls_eq_zero)

lemma Rhom_Rcls (x : B.RL U) :
    h.Rhom (p.Rcls x) = q.Rcls (s.Ract x) :=
  p.Rkernel.desc_π ..

instance : IsIso h.Rhom := by
  rw [isIso_iff_mono_and_epi, mono_iff, epi_iff]
  constructor
  · intro U x y e
    dsimp only at e
    apply p.WR.sheaf.sep
    apply ((p.loc_Rcls x).and (p.loc_Rcls y)).bind
    rintro V a ⟨⟨x',ex⟩,⟨y',ey⟩⟩
    have c : q.Rcls (s.Ract x') = q.Rcls (s.Ract y') := by
      rw [← h.Rhom_Rcls, ← h.Rhom_Rcls, ex, ey, ← h.Rhom.natural, ← h.Rhom.natural,e]
    have l := loc_sub_RRead c
    rw [s.relabel.loc_iff] at l
    apply l.mono
    intro W b k
    rw [← Ract_pull, ← Ract_pull, ← map_sub, h.read_Ract] at k
    rw [p.WR.res_comp,p.WR.res_comp, ← ex, ← ey, res_Rcls, res_Rcls]
    exact k.sub_Rcls
  · intro U y
    have l := q.loc_Rcls (show q.WR (s.relabel.obj U) from y)
    rw [s.relabel.loc_iff] at l
    apply l.mono
    rintro V a ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := s.Ract.surjective x
    exact ⟨p.Rcls x, (h.Rhom_Rcls x).trans hx⟩

def Riso : s.relabel.Iso p.WR q.WR := ⟨asIso h.Rhom⟩

@[simp] lemma Riso_Rcls (x : B.RL U) :
    h.Riso.app (p.Rcls x) = q.Rcls (s.Ract x) :=
  h.Rhom_Rcls x

lemma ext_Rcls {σ : P.Relabel} {Y : P.RAb} {e d : σ.Iso p.WR Y}
    (he : ∀ ⦃U⦄ (x : B.RL U), e.app (p.Rcls x) = d.app (p.Rcls x)) : e = d :=
  congrArg Relabel.Iso.mk (Iso.ext (p.WR_ext he))

lemma Riso_one (p : B.Privacy) :
    (maps_one p).Riso = .refl _ := ext_Rcls fun _ x => (maps_one p).Riso_Rcls x

lemma Riso_mul (k : t.Maps q r) :
    (k.mul h).Riso = h.Riso.trans k.Riso :=
  ext_Rcls fun _ _ => by
    erw [Riso_Rcls, mul_Ract, h.Riso.trans_app k.Riso, Riso_Rcls, Riso_Rcls]
    rfl

lemma Riso_cast (k : t.Maps p q) (e : s = t) :
    h.Riso = k.Riso.cast (congrArg relabel e.symm) := by subst e; rfl

lemma conj_rsmul (a : ℝ) :
    h.Riso.conj h.Riso (p.rsmul a) = q.rsmul a := by
  rw [Relabel.Iso.conj_eq_iff]
  apply p.WR_ext
  intro U x
  simp [Relabel.pull_map_apply,Relabel.Iso.hom_apply,Ract_smul]

lemma conj_Wι :
    (h.iso ℤ).conj h.Riso p.Wι = q.Wι := by
  rw [Relabel.Iso.conj_eq_iff]
  apply p.W_ext
  intro U x
  simp [Relabel.pull_map_apply,Relabel.Iso.hom_apply,Ract_toRL]

lemma sub_RGroup (k : s.Maps A D) :
    h.Riso.sub (A.RGroup p) = D.RGroup q := by
  rw [← Subobject.part_injective.eq_iff, Relabel.Iso.sub_part, Relabel.Iso.part_eq_iff]
  intro U x
  rw [RGroup_apply,RGroup_apply,s.relabel.loc_iff]
  apply iff_of_eq; congr 1; funext V a
  rw [Relabel.Iso.natural, s.Ract.surjective.exists]
  simp only [k.read_Ract, ← h.Riso_Rcls, AddEquiv.apply_eq_iff_eq]

lemma part_Rball (r : ℝ) :
    h.Riso.part (p.Rball r) = q.Rball r := by
  rw [Relabel.Iso.part_eq_iff]
  intro U x
  rw [Rball_apply,Rball_apply,s.relabel.loc_iff]
  apply iff_of_eq; congr 1; funext V a
  rw [Relabel.Iso.natural, s.Ract.surjective.exists]
  simp only [← h.Riso_Rcls, AddEquiv.apply_eq_iff_eq]
  congr! 3
  rw [← (s.homeo V).forall_congr_right]
  simp

lemma conj_incl (k : s.Maps A D) :
    (h.groupIso k ℤ).conj (h.Riso.restrict (h.sub_RGroup k)) (A.incl p) = D.incl q := by
  rw [← cancel_mono (D.RGroup q).arrow, incl_arrow,
    ← h.Riso.restrict_conj (h.sub_RGroup k), ← Relabel.Iso.conj_comp, incl_arrow,
    Relabel.Iso.conj_comp _ (h.iso ℤ), conj_arrow, conj_Wι]

variable [P.Saturated]

lemma part_arch_ball (k : s.Maps A D) (hp : p ≤ A) (hq : q ≤ D) (r : ℝ) :
    (h.Riso.restrict (h.sub_RGroup k)).part ((A.arch hp).ball r) = (D.arch hq).ball r := by
  rw [arch_ball, arch_ball, Relabel.Iso.part_preimage _ h.Riso,
    Relabel.Iso.restrict_conj, part_Rball]

lemma conj_arch_scalar (k : s.Maps A D) (hp : p ≤ A) (hq : q ≤ D) (r : ℝ) :
    let e := h.Riso.restrict (h.sub_RGroup k)
    e.conj e ((A.arch hp).scalar r) = (D.arch hq).scalar r := by
  dsimp only
  rw [← cancel_mono (D.RGroup q).arrow, arch_scalar,
    ← h.Riso.restrict_conj (h.sub_RGroup k), ← Relabel.Iso.conj_comp, arch_scalar,
    Relabel.Iso.conj_comp _ h.Riso, Relabel.Iso.restrict_conj, conj_rsmul]

end Maps

def WRAction {G : Type*} [Monoid G] (ρ : G →* B.Sym) (h : ∀ g, (ρ g).Maps p p) :
    Relabel.Action (B.relabelHom.comp ρ) p.WR where
  act g := (h g).Riso
  act_one := ((h 1).Riso_cast (maps_one p) (map_one ρ)).trans (by rw [Maps.Riso_one])
  act_mul g k :=
    ((h _).Riso_cast ((h g).mul (h k)) (map_mul ρ g k)).trans (by rw [(h k).Riso_mul (h g)])

end BSD.Probe.Stone.Sym

namespace BSD.P2.Realization
open Box Probe P3.Vol

variable (R : Realization) (g : R.Γ) (D : R.Rect)

@[instance_reducible]
def upArchAction : Relabel.Action R.ρUp R.q.up.WR where
  act g := (R.symmUp_maps_q g).Riso
  act_one := (Stone.Sym.WRAction R.symmUp R.symmUp_maps_q).act_one
  act_mul := (Stone.Sym.WRAction R.symmUp R.symmUp_maps_q).act_mul

lemma conj_Wι :
    ((R.upAction ℤ).act g).conj (R.upArchAction.act g) R.q.up.Wι = R.q.up.Wι :=
  (R.symmUp_maps_q g).conj_Wι

lemma sub_RGroup :
    (R.upArchAction.act g).sub ((R.field D).RGroup R.q.up) =
      (R.field (reindex (g none) D)).RGroup R.q.up :=
  (R.symmUp_maps_q g).sub_RGroup (R.symmUp_maps_rect g D)

@[instance_reducible]
def archIso : Ban.Reiso (R.ρUp g) (R.V D).arch (R.V (reindex (g none) D)).arch where
  toIso := (R.upArchAction.act g).restrict (R.sub_RGroup g D)
  part_ball := (R.symmUp_maps_q g).part_arch_ball (R.symmUp_maps_rect g D)
    (R.q_le_field _) (R.q_le_field _)
  conj_scalar := (R.symmUp_maps_q g).conj_arch_scalar (R.symmUp_maps_rect g D)
    (R.q_le_field _) (R.q_le_field _)

lemma conj_archEmbed :
    (R.archIso g D).conj (R.upArchAction.act g) (R.archEmbed D) =
      R.archEmbed (reindex (g none) D) :=
  Relabel.Iso.restrict_conj _ (R.sub_RGroup g D)

lemma conj_V_incl :
    (R.labelIso g (.of ℤ ℤ) D).conj (R.archIso g D).toIso (R.V D).incl =
      (R.V (reindex (g none) D)).incl :=
  (R.symmUp_maps_q g).conj_incl (R.symmUp_maps_rect g D)

@[instance_reducible]
def archAction : Ban.Reaction R.ρUp R.W.arch where
  toAction := R.upArchAction.restrict fun g => R.sub_RGroup g base
  part_ball g := (R.archIso g base).part_ball
  conj_scalar g := (R.archIso g base).conj_scalar

lemma conj_incl :
    ((R.modAction 0).act g).conj (R.archAction.act g) R.W.incl = R.W.incl :=
  R.conj_V_incl g base

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
