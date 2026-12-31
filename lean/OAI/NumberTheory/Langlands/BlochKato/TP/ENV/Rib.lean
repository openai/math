module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.HullUnary
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.PinWarp

/-!
# Column injections

We build the comparison maps needed to control coefficients by a negative
Tate lattice. The pull test follows by the divisibility and basis-change
calculation in `minus_feed`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC Shader Coat

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

namespace Rib

variable {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {g : Gleam p X (tack K)}
  (ctr : Counter S ρ g)
  {n : ℕ} (low : S.n ≤ n)
  {U : Staff X Unit} {N : Coat (minus p n) U}
  {x : ℕ} {a c r : ℝ} {i : I} {m : ℕ} {d v : Paint K}

local notation "e" => timer p (tack K x)
local notation "sp" => Fabric.powSpokes (X.F m)
local notation "negpeek" => peek N x 0 r m
local notation "lit" => Gleam.lit g m x

variable (N x r i m) in
def raw : ((U.patch x 0 r).F m).Op ((X.F m).pow I) ∅ (N.due x 0 r m) :=
  ((sp I).inl ∅ i).putL (((sp Unit).pr ∅ ()).putL negpeek)

private def basis (p : ℕ) [Fact p.Prime] (i : I) : Matrix I Unit (Light p) :=
  .of fun j _ => if j = i then 1 else 0


variable (N g x r i m) in
private theorem project (j : d + N.due x 0 r m ≤ v) (z) :
    (sp I).capCol [e] ∅ v (((raw N x r i m).capMap [e] j).f z) =
      glide ((lit).capOne ∅ v) (basis p i)
        ((sp Unit).capCol [e] ∅ v (((negpeek).capMap [e] j).f z)) := by
  rw [raw,Op.putL,Op.putL,Op.capMap_pay,Op.capMap_comp _ _ _ j (add_zero v).le,
      Op.capMap_pay,Op.capMap_comp _ _ _ j (add_zero v).le]
  funext k
  refine ((sp I).capPr_inl [e] ∅ v k i
    ((sp Unit).capCol [e] ∅ v (((negpeek).capMap [e] j).f z) ())).trans ?_
  rw [glide,matVec_apply,Fintype.sum_unique,Matrix.map_apply,basis,Matrix.of_apply]
  split
  · rw [map_one]; rfl
  · rw [map_zero]; rfl


variable (nw : N.Cushioned (square ℚ p (-(n : ℤ))) g) (ow : O.Cushioned ρ g)

include nw ow ctr low

private theorem at_level (le : c ≤ r) :
    ∃ f : ((U.patch x 0 r).F m).Op ((T.patch x a c).F m) ∅ 0,
      ((O.peek x a c m).putR f).Matches (raw N x r i m) := by
  obtain ⟨D,h⟩ := S.minus_feed ρ le low (continuous_square p ℚ (-(n : ℤ))) Counter.inv a m (basis p i)
  let dec := (N.probe x 0 r m).dec
  let lantern := (lit).lantern (sp I) (sp Unit) D
  suffices k : Likely S ρ g x a c m (raw N x r i m) (lantern.comp dec) from k.realize ow ctr
  have pk := nw.peek x 0 r m
  refine ⟨pk.pay,fun {d v} j dv z => ?_⟩
  let φ := (lit).capOne ∅ v
  rw [project g N,Taut.comp_cap,Hom.comp_f,LinearMap.comp_apply]
  unfold lantern
  rw [Lit.lantern_cap,
    ← glide_across ((lit).capOne ∅ d) φ _ (fun l => (Hom.ext_apply ((lit).cap_up _ _ dv l)).symm)]
  refine across_inj _ (ctr.red_inj (x := x) (m := m) (radReg_empty _ _)
    ((minus p n).red_Q_ne_zero r) v) ?_
  rw [← glide_mul, ← glide_smul, glide_congr _ h.symm (ctr.flat.cap_kills _),
    glide_smul,glide_mul,pk.test j dv z,glide_comm,across_comm]


private theorem one (x r a c i) :
    ∃ f : (U.patch x 0 r).CoOp (T.patch x a c) ∅ 0, c ≤ r →
      ∀ m, ((O.peek x a c m).putR (f.op m)).Matches (raw N x r i m) := by
  by_cases h : c ≤ r
  · let ok := (nw.license x 0 r).toOK
    have sync := (ok.peek.putLeft ((X.powSpokes Unit).proj ∅ ())).putLeft ((X.powSpokes I).incl ∅ i)
    obtain ⟨f,hf⟩ := (ow.license x a c).toOK.makeCo sync (fun m => (ok.good m).nn)
      (fun _ => at_level ctr low nw ow h)
    exact ⟨f,fun _ => hf⟩
  · exact ⟨0,fun k => (h k).elim⟩

theorem build : ∃ f : Rib U T, f.Injected N O := by
  choose f hf using one ctr low nw ow
  exact ⟨⟨f⟩,⟨fun x _ a _ le i => hf x _ a _ i le⟩⟩

end Rib
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
