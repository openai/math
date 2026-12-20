module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.System
import OAI.NumberTheory.BSD.RADCOM.EC.Local.FrobSector
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# Crossing assembly

Transport for the class of all phase systems from prepared systems
(on vertical axes), simultaneously.

Reduce the support test on two witnesses to the five-cable test.
The evaluations pick out the Frobenius permutation to use; horizontal
sites assigned accordingly.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet
open scoped Quaternion

variable [EvalTheory] {T : Tower} {W : Coh} [W.Coords] {P : GoodSet}

namespace Setup

open OAI.NumberTheory.RankCircuits

variable (Γ : Setup T W P)

def phi (x : T.E.dyadic) : T.E.dyadic :=
  ⟨T.E.gal Γ.ω.focus.frob x, by simpa only [Curve.gal_dyadic] using x.prop⟩

lemma phi_inj : Function.Injective Γ.phi := by
  intro x y e
  exact Subtype.ext ((T.E.gal _).injective (congrArg Subtype.val e))

lemma adjacent_comp (h : Γ.Valid)
    (i : T.E.dyadic → T.E.dyadic) (hi : Function.Injective i) :
    Γ.Adjacent (Γ.phi ∘ i) i where
  injective := Γ.phi_inj.comp hi
  sector j := by
    obtain ⟨F,hF⟩ := T.E.exists_frob_sector h.good_p (i j).prop
    refine ⟨(Γ.ω.focus.restr F).zone, AV.mem_zone.mpr rfl, ?_⟩
    intro v hv
    simpa only [Function.comp_apply, phi, zpow_one]
      using hF v Γ.ω.focus (AV.mem_zone.mp hv) 1

lemma phi_rel (h : Γ.Valid) (x) :
    Γ.phi (Γ.phi x) - T.E.tr Γ.p • Γ.phi x + (Γ.p.val : ℤ) • x = 0 := by
  rw [natCast_zsmul]
  exact Subtype.ext (T.E.frob_dyadic h.good_p Γ.ω.focus.isFrob_frob x.prop)

omit [EvalTheory] in
lemma axes {y w : ℕ} (hy : y % 8 = 4) (hw : w % 8 = 4) (hne : y ≠ w) :
    Axes.Valid ⟨y,w,0,8,16⟩ where
  nodup := by simp; omega
  color := by
    simp [Axes.supp, color]
    omega

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [W.Scaled] [W.RRegular P]
variable [HorizontalTheory] [BenchTheory]

lemma relation {Γ : Setup T W P} (gear : Γ.HasShuttle)
    {f g : Γ.Pin} (hf : f.Valid) (hg : g.Valid) (hne : f.y ≠ g.y)
    {B C : Box} {a b x y : Z ⊤} (w : f.Lit B a b) (w' : g.Lit C x y) :
    a.s⁻¹ * b.s - (T.E.tr Γ.p : ℍ) + Γ.p.val * (y.s⁻¹ * x.s) = 0 := by
  obtain ⟨H,I,J,hH,hI,hJ,t⟩ := HorizontalTheory.triple hf.toRun.toValid.good_p hf.motor
    (z₀:=0) (z₁:=8) (z₂:=16) (i:=Γ.phi ∘ Γ.phi) (j:=Γ.phi) (k:=id)
    (by decide) (by simp [color]) (Γ.phi_rel hf.toRun.toValid)
  obtain ⟨L,hl,left,la,lb⟩ :=
    gear.get hf w (Γ.adjacent_comp hf.toRun.toValid _ Γ.phi_inj) rfl rfl hH hI
  obtain ⟨R,hr,right,rb,rc⟩ :=
    gear.get hg w' (Γ.adjacent_comp hg.toRun.toValid _ Function.injective_id)
      rfl rfl hI hJ
  let F : Bench T W.C T.E.dyadic :=
    ⟨L,R,H,I,J,⟨f.y,g.y,0,8,16⟩⟩
  have valid : F.Valid Γ.d Γ.ω :=
    ⟨axes (hf.axes.mod _ hf.memY) (hg.axes.mod _ hg.memY) hne,
     hl,hr,hH.valid,hI.valid,hJ.valid⟩
  have links : F.Links Γ.d Γ.ω Γ.Y.c (T.E.tr Γ.p) Γ.p.val := ⟨la,lb,rb,rc,t⟩
  simpa only [Int.cast_natCast] using BenchTheory.test hf.motor.toEngine valid links
    left right a.s_ne_zero y.s_ne_zero

end Setup

section
variable [W.RRegular P]

section
variable [T.CoreBridge]

def tagged (P : GoodSet) [W.RRegular P] (Y : Tests T W.N) (K : ℝ)
    (i : ℕ) (F : PhaseRF W P ⊤) : Prop :=
  ∃ (S : Finset ℕ) (v : PhaseV T W P ⊤), PhaseV.Axes S ∧ v.Prepared S K Y ∧
    i ∈ S ∧ ∃ A : HMat ℕ, A.DP S ∧ F = v.phase A

lemma to_pin {Γ : Setup T W P} (h : Γ.Run)
    {i F} (hF : tagged P Γ.Y Γ.K i F)
    {B w a b} (hw : F.Witness Γ.ω Γ.d B w a b) :
    ∃ f : Γ.Pin, f.y = i ∧ f.Valid ∧ f.Lit B a b := by
  obtain ⟨S,v,hS,hv,hi,A,ha,rfl⟩ := hF
  let f : Γ.Pin := ⟨S,v,i,A - A.diagonal i • HMat.diagId {i},w⟩
  refine ⟨f,rfl,⟨h,hS,hi,hv,ha.erase hi⟩,?_⟩
  obtain ⟨q,hq⟩ := ha.rat i
  have ep : f.width (fun _ => q) = A := by
    simp [f, Setup.Pin.width, diag_singleton, ← hq, Rat.cast_smul_eq_qsmul]
  refine ⟨fun _ => q, fun _ => Rat.cast_pos (K := ℝ) |>.mp (hq.symm ▸ ha.pos hi), ?_⟩
  unfold Setup.Pin.phase
  rw [ep]
  exact hw

end

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [W.Scaled]
variable [HorizontalTheory] [BenchTheory] [PriceTheory] [VerticalTheory] [MotorTheory]

lemma tested {Y : Tests T W.N} {K : ℝ} (h : PhaseV.CalibrationInput P Y K)
    (hs : ∀ ⦃y⦄, PhaseV.Axes y → ∃ v : PhaseV T W P ⊤, v.Prepared y K Y) :
    PhaseRF.Tested T.E.tr (tagged P Y K) where
  valid := by
    rintro _ _ ⟨_,_,_,hv,_,_,ha,rfl⟩
    exact hv.phase ha
  rich i j := by
    let k := 8*(i+j)+4
    have hk : PhaseV.Axes {k} := ⟨by simp, by simp; omega⟩
    obtain ⟨v,hv⟩ := hs hk
    exact ⟨k,_,by omega,by omega,_,v,hk,hv,Finset.mem_singleton_self _,_,.diagId _,rfl⟩
  test {i j F H} ne hF hH {p} hp {d} hd ω _ _ _ _ _ _ _ _ w w' := by
    let Γ : Setup T W P := ⟨Y,K,p,d,ω⟩
    have r := MotorTheory.setup Γ ⟨h,hp,hd⟩
    obtain ⟨f,rfl,hf,w⟩ := to_pin r hF w
    obtain ⟨g,rfl,hg,w'⟩ := to_pin r hH w'
    exact Setup.relation (VerticalTheory.setup Γ (PriceTheory.setup Γ)) hf hg ne w w'

end

public theorem crossingTheory
    [HorizontalTheory] [BenchTheory] [PriceTheory] [VerticalTheory] [MotorTheory]
    [PhaseRF.SupportTheory] :
    PhaseV.CrossingTheory where
  rotation {T} _ _ _ {W} _ _ _ {P} _ {Y K} h hs := by
    obtain ⟨R,trace,t⟩ := PhaseRF.SupportTheory.rotations (tested h hs)
    refine ⟨R,trace,?_⟩
    intro y hy v hv A ha
    obtain ⟨i,hi⟩ := hy.nonempty
    exact t ⟨y,v,hy,hv,hi,A,ha,rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Braid
