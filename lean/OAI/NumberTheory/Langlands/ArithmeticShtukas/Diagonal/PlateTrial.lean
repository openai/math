module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.PlateMake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Border.ConeTrial
public import OAI.NumberTheory.Langlands.TrialBasic

/-!
# Ranks of trials on plates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Trial
variable {K : Ac.{0}} {V : K.op → Type} {I : Type} {X : K.op}

abbrev primal (V : K.op → Type) : K → Type := fun X => V X.op

def Mirrors (t : PPTrial V I X) (j : PPTrial (primal V) I X.unop) : Prop :=
  ∀ (P : RawPP K.op) (x : ∀ {Y}, V Y → P.pred Y) (m : ∀ {Y}, I → P.pred Y),
    j.read (S := Weather.reverse P) (fun i => x i) (fun i => m i) =
      (t.read x m : P.pred X)

theorem mirrors (t : PPTrial V I X) : ∃ j, Mirrors t j := by
  induction t with
  | var v => exact ⟨.var v,fun _ _ _ => rfl⟩
  | top => exact ⟨.bot,fun _ _ _ => rfl⟩
  | bot => exact ⟨.top,fun _ _ _ => rfl⟩
  | map f _ ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨.pre f.unop j,fun P x m => congrArg (P.map f) (h P x m)⟩
  | pre f _ ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨.map f.unop j,fun P x m => congrArg (P.pre f) (h P x m)⟩
  | sup _ _ a b =>
    obtain ⟨j,h⟩ := a
    obtain ⟨l,g⟩ := b
    exact ⟨.inf j l,fun P x m => congrArg₂ (· ⊓ ·) (h P x m) (g P x m)⟩
  | inf _ _ a b =>
    obtain ⟨j,h⟩ := a
    obtain ⟨l,g⟩ := b
    exact ⟨.sup j l,fun P x m => congrArg₂ (· ⊔ ·) (h P x m) (g P x m)⟩

end Trial

open FundamentalCurve Border TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J'] {X : B.R.N}
local notation "P" => L.prod J
local notation "Q" => L.prod J'
local notation "R" => T.prod J
local notation "ιₚ" => WireSys.Sub.incl (L.prodSub J)

namespace Carousel

variable {A : T.Atlas} (c : Carousel A L J J')
    {a b d t : ℝ} {u w : NNReal}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [LevelSourceAPI] [HaveDiagLength]

variable {s : Bite T.K} (hs : s.Stable L.H)

omit [B.R.NeutralTensor] [T.ProductLaws] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [LevelSourceAPI] [HaveDiagLength] in
private theorem spot (s : Bite T.K) {a} (ha : 0 ≤ a) :
    Arc.spot (s.cell : Set _) a = (s.layer a).toFun := by
  rw [Bite.layer,Profile.Cell.coe_layer,max_eq_left ha]; rfl

def beam (s : Bite T.K) (a b : ℝ) (j : PPTrial (P).pred Unit X) :=
  rays (A.arc c.y c.x) j (ιₚ).app (fun _ => a) (s.width b) s.cell b

include hs in
theorem trial [A.Unit] (ha : a ∈ Set.Icc 0 b) {D} (hb : b ≤ D)
    (t : PPTrial (P).op.pred Unit X.op) (j : PPTrial (P).pred Unit X)
    (h : Trial.Mirrors t j) :
    (c.plate s D).trial c.res.op a b t =
      (P).mass X * (b*s.mass) - rk (c.beam s a b j) := by
  let Y := A.tapeWire (s.width b)
  let q : (Q).pred (X ⊗ₒ Y) :=
    t.read (S := (Q).op.toRawPP.pull (tRight Y.op))
      ((c.plate s D).projected c.res.op b)
      (fun _ => (c.plate s D).flag c.res.op b a _)
  have eq : q =
      j.read (S := (Q).toRawPP.pull (tRight Y))
        (fun p => (c.plate s D).projected c.res.op b ((P).toOp _ p))
        (fun _ => (c.plate s D).flag c.res.op b a _) :=
    (h ((Q).op.toRawPP.pull (tRight Y.op)) ((c.plate s D).projected c.res.op b)
      (fun _ => (c.plate s D).flag c.res.op b a _)).symm
  have hb0 := ha.1.trans ha.2
  have e : c.wide q = c.beam s a b j := by
    rw [eq,beam,rays,spot s ha.1,spot s hb0]
    apply (c.wide.toHom.pull (tRight Y)).app_read_of
    · intro Z p
      exact (congrArg c.wide.app (c.projected hs hb p)).trans (c.res_slot hs le_rfl p)
    · intro Z _
      exact (congrArg c.wide.app (c.flag hs ha.2 hb Z)).trans
        ((c.res_slot hs (s.width_mono ha.2) ⊥).trans
          (by rw [(ιₚ).app_bot]; exact (c.dReady (s.width_mono ha.2)).wCut_bot))
  change (Q).mass (X ⊗ₒ Y) - rk q = _
  rw [← e,c.wide.rk_app]
  change (T.prod J').mass (X ⊗ₒ Y) - _ = (R).mass X * _ - _
  rw [(T.prod J').mass_tensor,Tower.ProductLaws.mass,Tower.ProductLaws.mass,
    Tower.ProductLaws.mass,length A,s.coe_width hb0]

def number (a b : ℝ) (z : T.Z) (j : PPTrial (P).pred Unit X) :=
  (T.diagRead c.y c.x z b).val j (ιₚ).app (fun _ => a)

variable {I : Type} {U : UFrame I} {S : I → Bite T.K}

section
omit [LevelSourceAPI]

omit [A.Valid] in
theorem fixed (a b) (z) {h} (hh : h ∈ L.H) (j : PPTrial (P).pred Unit X) :
    c.number a b (z*(1,h)) j = c.number a b z j := by
  have e := c.diagLaws.val_act (T.here c.x (1,h)) z b j (ιₚ).app (fun _ => a)
  rw [T.here_ne c.hinge.ne.symm,T.here_self,inv_one,one_mul,scale_one] at e
  simp only [fixedHere _ _ hh,one_mul] at e
  exact e

theorem count [A.Unit] (H : Focus L.H U S) (ha : a ∈ Set.Icc 0 b)
    (j : PPTrial (P).pred Unit X) :
    Tendsto (fun i => rk (c.beam (S i) a b j) / (S i).mass) U.f (𝓝 (c.number a b 1 j)) := by
  have hb := ha.1.trans ha.2
  refine (ray_tendsto (A.arc c.y c.x) j (ιₚ).app (fun _ => a)
      (fun i => (S i).width b) (fun i => (S i).cell) b (μ := kappa T.K)
      (.of_forall fun z => (c.diagLaws.lines z).good _) (fun _ => ha)
      (fun i => (S i).cell.measurableSet) (fun i => (S i).mass_pos)
      (fun i => by rw [mul_comm]; exact ((S i).coe_width hb).symm)
      (fun i => by rw [spot _ hb]; exact c.diag.shows le_rfl) _ ?_).congr ?_
  · intro ε hε
    have hc : Continuous fun z => c.number a b z j :=
      (c.diagLaws.continuous_val j).comp (continuous_id.prodMk
        (continuous_const (y := (b,(fun Y => (ιₚ).app (X := Y)),fun _ => a))))
    filter_upwards [H.near (hc.tendsto 1 (Metric.ball_mem_nhds _ hε))] with i hi z hz
    obtain ⟨u,hu,k,hk,rfl⟩ := hi z hz
    rw [← Real.dist_eq]
    change dist (c.number a b (u * (1,k)) j) _ ≤ ε
    rw [c.fixed _ _ _ hk]
    exact le_of_lt hu
  · intro i
    rw [c.diag.mult,A.mult,mul_one]
    rfl

end

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {G H : Stock B.R.N.op (Slots.store κ)}
  {σ : SpoolData B.R.N.op} {z : Stage σ (Slots.store κ)}

theorem tests [A.Unit] (wt : ∀ X, σ.mass X = len B.R.N X.unop)
    {k : Sky z G H} {g : Console M.op (P).op G}
    (north : TrueNorth c.x c.y g k.w) (F : Focus L.H U S)
    (hb : 0 < b) {D} (hd : b ≤ D) (ha : a ∈ Set.Icc 0 b)
    (t : PPTrial (P).op.pred Unit X.op) :
    Tendsto (fun i => (c.plate (S i) D).trial c.res.op a b t / (S i).mass)
      U.f (𝓝 (Stage.Rotor.target k g a b t)) := by
  obtain ⟨j₀,h⟩ := Trial.mirrors t
  let j : PPTrial (P).pred Unit X := j₀
  have e : (P).mass X * b - Stage.Rotor.target k g a b t = c.number a b 1 j := by
    have n := north hb j (fun p => p) (fun _ => a)
    refine Eq.trans ?_ n
    unfold Weather.trace Stage.Rotor.target
    dsimp only
    congr 1
    · rw [Wires.len_eval,Stage.rank_root,wt,max_eq_left hb.le]
      change (R).mass X * b = _
      rw [Tower.ProductLaws.mass]
      exact mul_comm _ _
    · exact congrArg ((len z.D.C).sb) (h (z.root.toAF.seq (z.D.W.eval b)).pp.toRawPP
        (Stage.bare k g b) (fun _ => Depths.D (b-a) _)).symm
  rw [← sub_sub_self ((P).mass X * b) (Stage.Rotor.target ..),e]
  refine (tendsto_const_nhds.sub (c.count F ha j)).congr fun i => ?_
  rw [c.trial (F.stable i) ha hd t j h, sub_div,← mul_assoc,
    mul_div_cancel_right₀ _ (S i).mass_pos.ne']

end Carousel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
