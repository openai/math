module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.ThroughCenter
public import OAI.NumberTheory.Langlands.SpoolSupply

/-!
# Static batteries and rotors in a display

In the spool a battery can have unit rank only in the limit. We can
always make it have rank one at every component, after stabilizing it
and passing to the through center.

Rotors at (static) wires also spool.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter Display
open scoped Ac Topology

variable [Serre.Available.{0}] [Brew] {I : Type} (U : UFrame I)

section
variable (P : I → Cloud)
local notation "A" => U.brew P

lemma calibrate (X : (A).N) (h : (A).W.rank X = 1) :
    ∃ F E : (A).N, (A).W.rank F = 1 ∧
      (∀ i, (P i).W.rank (U.pass P i E) = 1) ∧
      (∀ᶠ i in U.f, U.pass P i (X ⊗ₒ F) = U.pass P i E) := by
  let r i := (P i).W.rank (U.pass P i X)
  have hr : Tendsto r U.f (𝓝 1) := h ▸ U.tendsto_brew_rank P X
  choose F hF using fun i =>
    (P i).W.has_rank ((r i)⁻¹) (inv_nonneg.mpr ((P i).W.rank_nonneg _))
  have hlim : Tendsto (fun i => (P i).W.rank (F i)) U.f (𝓝 1) := by
    simp_rw [hF]
    simpa using hr.inv₀ one_ne_zero

  let F' : (A).N := U.feed P F ⟨2,hlim.eventually (ge_mem_nhds (by norm_num))⟩
  let E (i : I) := if 0 < r i then U.pass P i (X ⊗ₒ F') else tUnit (P i).N
  have hE (i) : (P i).W.rank (E i) = 1 := by
    unfold E
    split
    · rename_i hi
      change (P i).W.rank (U.pass P i X ⊗ₒ F i) = 1
      rw [(P i).R.rank_tensor, hF]
      exact mul_inv_cancel₀ hi.ne'
    · exact (P i).R.rank_unit
  refine ⟨F', U.feed P E ⟨1,.of_forall fun i => (hE i).le⟩,
    tendsto_nhds_unique (U.tendsto_brew_rank P F') hlim, hE, ?_⟩
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with i hi
  exact (ite_eq_left hi).symm

lemma brew_ae {X Y : (A).N} {f g : Mor X Y}
    (h : ∀ᶠ i in U.f, (U.pass P i).map f = (U.pass P i).map g) :
    (A).W.wire.map f = (A).W.wire.map g := by
  rw [← U.bmat_wire, ← U.bmat_wire P X Y g]
  exact U.bmat_congr_ae _ _ _ _ _ (h.mono fun _ hi => congrArg _ hi)

omit [Serre.Available] [Brew] in
private lemma local_inv (C : Ac.{0}) (X Y : C) :
    ∃ f : Mor X Y, ∃ g : Mor Y X, X = Y → f ≫ₐ g = aid X ∧ g ≫ₐ f = aid Y := by
  by_cases h : X = Y
  · subst Y
    exact ⟨aid X,aid X,fun _ => ⟨Mor.aid_seq _,Mor.aid_seq _⟩⟩
  · exact ⟨0,0,fun k => (h k).elim⟩

lemma brew_iso {X Y : (A).N} (h : ∀ᶠ i in U.f, U.pass P i X = U.pass P i Y) :
    ∃ f : Mor X Y, ∃ g : Mor Y X,
     (A).W.wire.map (f ≫ₐ g) = (A).W.wire.map (aid X) ∧
     (A).W.wire.map (g ≫ₐ f) = (A).W.wire.map (aid Y) := by
  choose f g p using fun i => local_inv _ (U.pass P i X) (U.pass P i Y)
  exact ⟨U.feedMor P X Y f, U.feedMor P Y X g,
    brew_ae U P (h.mono fun i hi => (p i hi).1), brew_ae U P (h.mono fun i hi => (p i hi).2)⟩
end

omit [Serre.Available] [Brew] in
lemma erase (A : Cloud) [A.Central] [Abel A.C.op] {X Y : A.N} {f g : Mor X Y}
    (h : A.W.wire.map f = A.W.wire.map g) :
    A.op.intoCenter.F.map f.op = A.op.intoCenter.F.map g.op := by
  exact Subtype.ext (congrArg A.W.mop h)

variable [Blend]
  {L : Type} {V : UFrame L} {D : DiskChart} {B : Cloud} {S : Slots B D V} {a : Band D}
  (R : Rig S a U) [Abel R.actor.C.op]


lemma resize (X : R.actor.N) (h : R.actor.W.rank X = 1) :
    ∃ F E : R.actor.N,
      R.actor.W.rank F = 1 ∧
      (∀ i, B.W.rank (U.pass (fun _ => B) i E) = 1) ∧
      Nonempty (IsoA (R.actor.op.intoCenter.F (X ⊗ₒ F).op) (R.actor.op.intoCenter.F E.op)) := by
  let P : I → Cloud := fun _ => B
  obtain ⟨F,E,hF,hE,hFE⟩ := calibrate U P X h
  obtain ⟨f,g,p,q⟩ := brew_iso U P hFE
  have p := congrArg R.static.mat p
  have q := congrArg R.static.mat q
  rw [R.static.mat_wire, R.static.mat_wire] at p q
  let S := R.actor.op.intoCenter.F
  refine ⟨F,E,hF,hE,⟨⟨S.map g.op, S.map f.op, ?_, ?_⟩⟩⟩
  · erw [← AF.map_seq, ← AF.map_aid]
    exact erase _ p
  · erw [← AF.map_seq, ← AF.map_aid]
    exact erase _ q

/-- Center a rotor, omitting the tensorator. -/
def centered (A : Cloud) {X : A.N} (v : Spigot X) : Spigot (A.intoCenter.F X) :=
  ⟨A.intoCenter.F v.carrier, A.intoCenter.F.map v.val⟩

omit [Serre.Available] [Brew] [Blend] in
lemma centered_rotor (A : Cloud) {X : A.N} {v : Spigot X} (h : v.Rotor A.W.rank) :
    (centered A v).Rotor A.center.W.rank := by
  have hc : centered A v = Spigot.map A.intoCenter.F.toSTFun v :=
    congrArg (fun f => Spigot.mk _ f) (Mor.seq_aid _).symm
  rw [hc]
  exact h.map _ (fun _ => rfl)

omit [Abel R.actor.C.op]

def part (i : I) {X : R.actor.N.op} (v : Spigot X) :
    Spigot ((U.pass (fun _ => B) i).op X) :=
  let F := (U.pass (fun _ => B) i).op
  ⟨F v.carrier, F.map v.val⟩


lemma static_rotor (h : Spigot.Supply B.wireMass.op.mass)
    (X : R.actor.N.op) :
    ∃ v : Spigot X, v.Rotor R.actor.wireMass.op.mass ∧
      ∀ i, (part U R i v).Rotor B.wireMass.op.mass := by
  choose t ht using fun i => h ((U.pass (fun _ => B) i).op X)
  have hr : Spigot.IsRank B.wireMass.op.mass :=
    ⟨B.W.rank_nonneg, fun f => (B.W.rank_iso f.unop).symm, B.W.rank_bip, B.R.rank_tensor⟩
  obtain ⟨bt,hv⟩ := U.spool_rotor (fun _ => B.wireMass.op) (fun _ => hr) X t ht
  exact ⟨_,hv,ht⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
