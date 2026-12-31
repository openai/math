module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Synchronizing unary realizations

We use peek cancellation with nonnegative fees over empty-cut slots:
higher fees needed en route then always incur monic payments, enough
to retain agreement of the realizations down the tower.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open DC Studio Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {K : Set D} {e : ℝ →+o D} {r s : D} {q : ℕ → D} {m n : ℕ}

namespace Studio.Warp

variable {X Y Z : Warp R D} {g : ∀ n, (X.F n).Op (Y.F n) K (q n)}

theorem sync_iff_square :
    X.Sync Y K g ↔ ∀ {m n} (h : m ≤ n),
      ((Y.downOp h K).putL (g n)).Matches ((g m).putR (X.downOp h K)) := by
  constructor
  · intro k m n h
    apply Op.Matches.of_map
    intro d t i j
    rw [Op.putL_map, Op.putR_map]
    exact Hom.ext_apply (k h i j)
  · intro k m n h d t i j z
    have E := (k h).map i j
    rw [Op.putL_map, Op.putR_map] at E
    exact congrArg (fun f => f.f z) E

theorem Sync.square (k : X.Sync Y K g) (h : m ≤ n) :
    ((Y.downOp h K).putL (g n)).Matches ((g m).putR (X.downOp h K)) :=
  sync_iff_square.mp k h

theorem Sync.putLeft (k : X.Sync Y K g) (f : Y.CoOp Z K 0) :
    X.Sync Z K (fun m => (f.op m).putL (g m)) := by
  apply sync_iff_square.mpr
  intro m n h
  rw [← Op.putL_assoc, f.down h, Op.putR_zeroFee, Op.putL_assoc, Op.put_assoc]
  exact (k.square h).putLeft _

def Sync.afford (k : X.Sync Y K g) (p : ∀ n, q n ≤ r) : X.CoOp Y K r where
  op n := (g n).pay (p n)
  down h := by
    rw [Op.putL_pay, Op.pay_putR]
    exact (k.square h) _ _

private theorem plain (F : Fabric R D) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F.Floating ∅ (s-r) :=
  ⟨_,F.monic_empty hs,sub_le_self _ hr⟩

namespace Probe.OK

variable {b : ℕ → ℝ} {p : Y.Probe Z e b} (ok : p.OK)
  {raw : ∀ n, (X.F n).Op (Y.F n) ∅ (q n)}

include ok

theorem cancel_pre {F : Fabric R D} {a c : F.Op (Z.F m) ∅ 0}
    (h : (p m).peek.putR a = (p m).peek.putR c) : a = c := by
  apply Op.ext_diag
  intro d
  have E := congrArg (fun f => f.map (le_refl (d+_))) h
  rw [Op.putR_map,Op.putR_map] at E
  exact Hom.ext_apply fun z => (ok.good m).peek_inj d (congrArg (fun f => f.f z) E)

theorem makeCo (sync : X.Sync Y ∅ raw) (nn : ∀ n, 0 ≤ q n)
    (lok : ∀ n, ∃ f : (X.F n).Op (Z.F n) ∅ 0, ((p n).peek.putR f).Matches (raw n)) :
    ∃ f : X.CoOp Z ∅ 0, ∀ n, ((p n).peek.putR (f.op n)).Matches (raw n) := by
  choose g k using lok
  refine ⟨⟨g,?_⟩,k⟩
  intro m n h
  apply ok.cancel_pre
  rw [← Op.putR_zeroFee (Z.downOp ..),← Op.putR_assoc,← Op.putR_assoc]
  apply Op.Matches.eq
  have p₁ := (ok.peek.square h).symm.putRight (g n)
  rw [Op.put_assoc] at p₁
  have p₂ := (k n).putLeft (Y.downOp h ∅)
  have p₃ := sync.square h
  exact ((p₁.trans p₂ (plain _ (ok.good m).nn (ok.good n).nn)).trans p₃
    (plain _ (ok.good m).nn (nn n))).trans ((k m).symm.putRight _)
      (plain _ (ok.good m).nn (nn m))

theorem makeBare (free : ∀ m, e (b m) ≤ 0) :
    ∃ f : Z.CoOp Y ∅ 0, ∀ m, (f.op m).Matches (p m).peek :=
  ⟨ok.peek.afford free,fun m => (Op.Matches.refl _).pay_left (free m)⟩

theorem makeLight (free : ∀ m, e (b m) ≤ 0) :
    ∃ f : Y.CoOp Z ∅ 0, ∀ m, ((p m).peek.putR (f.op m)).Matches (Op.id ..) := by
  refine ⟨ok.veil.afford free,fun m => ?_⟩
  change ((p m).peek.putR ((p m).veil.pay (free m))).Matches _
  rw [Op.putR,Op.comp_pay,(ok.good m).peek_veil]
  exact (((Op.Matches.refl _).pay_left _).pay_left _).pay_left _

end Probe.OK
end Studio.Warp
end OAI.NumberTheory.Langlands.BlochKato.TP
