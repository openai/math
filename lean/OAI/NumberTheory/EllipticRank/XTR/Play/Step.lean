module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Walk
public import OAI.NumberTheory.EllipticRank.XTR.Play.Curves

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Heat _root_.OAI.NumberTheory.RankCircuits.Normal
namespace Deck

variable {a r s : ℝˢ} {f : Fuel}

/-- Two-flag calculation (prefix, signed singleton). Squared-hinge
difference for actual-vs-Gaussian step, via prediction responses plus
error cost. -/
private theorem raw_heat (m : accuracy.Mod a) (ns : accuracy.Mod s) (nr : accuracy.Mod r)
    (lo : δ⁻¹ ≤ s) (p : 0 < s)
    (d : Deck E) (t : Gain)
    (small : accuracy.Mod (J*t.val^2))
    (e : s^2 + f.val*t.val^2 = r^2)
    (A : E.Ray) (u : Pairing) (b : Bit) :
    let X := d.X u b
    let D := A.bend (slope G a s m ns)
    let C := A.bend (lamp G a s p)
    |((A+t.on X).bend (hot G a s m ns)).energy -
        (A.bend (hot G a r m nr)).energy -
        (2*t.cash G)*(X.pair D) -
        t.cash G ^ 2 * (d.sqTap u b C - G.res f.val * C.tr)| ≤
      t.cash G ^ 2 * (G.res (2*δ⁻¹) + 8*burn X clip) := by
  dsimp only
  unfold sqTap tap cash burn punch
  rw [d.wind,show G.res f.val = G.res' f.val (by trop) from rfl,
    show G.res (2*δ⁻¹) = G.res' (2*δ⁻¹) (by trop) from rfl]
  pilot E; intro w; stage (A w) (d.X u b w)
  intro x y; intros; dsimp [Heat.slope,lamp,hot,Gain.curve,peeling]
  rw [wallop_eq]
  have alg (q c z y) :
      sign b * ((sign b*q + c*y)*z - c*(y*z)) = q*z := by
    rcases signs b with rfl|rfl <;> simp only [sign_plus,sign_minus] <;> ring
  rw [alg,add_right_comm x _ a]
  simpa only [pow_two,mul_one] using local_heat f lo small (x+a) y e

/-- Cost calculation using predictions. -/
private theorem through (t : Gain)
    (small : accuracy.Mod (J*t.val^2))
    {H K X Gap Burn : G.R}
    (err : |H - K - (2*t.cash G)*X - t.cash G ^ 2 * Gap| ≤
            t.cash G ^ 2 * (G.res (2*δ⁻¹) + 8*Burn))
    (tiny : Burn ≺ₐ[dGoal G] 1)
    (zero : X =ₐ[jGoal G] 0)
    (matchgap : Gap ≺ₐ[aim G] 1) :
    G.res J * (H-K) ≺ₐ[aim G] 1 := by
  have m1 : G.res J * (t.cash G ^ 2) ≼ₐ[aim G] 1 := by xrtrop only [small]
  have m2 : G.res J ≼ₐ[jGoal G] 1 ∧ 0 < G.res J ∧
      aim G ≼ₐ[jGoal G] 1 ∧ aim G ≼ₐ[dGoal G] 1 ∧ G.res (2*δ⁻¹) ≺ₐ[aim G] 1 := by rtrop
  xtrop

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

variable {d : Deck (room Ω pos)}
variable {g : Gain} {v : Weights} {n : ℕˢ} {sd : ℝˢ}

/-- Lindeberg replacement: hot energy of next prefix versus current.
Difference tiny at accuracy even times J. -/
theorem Late.step (l : d.Late f) (free : d.Free) (w : Walk f g v n sd)
    (m : accuracy.Mod a) (b : Bit)
    (i : Bank) (lt : hval i < n) :
    G.res J *
      (((d.line g v b (hval i+1)).bend
          (hot G a (blur f g v (hval i+1)) m (w.soft _))).energy -
        ((d.line g v b (hval i)).bend
          (hot G a (blur f g v (hval i)) m (w.soft _))).energy)
        ≺ₐ[aim G] 1 := by
  set s := blur f g v (hval i+1)
  set r := blur f g v (hval i)
  have lo : δ⁻¹ ≤ s := (blur_sq ..).1
  have p : 0 < s := by trop
  set A := d.line g v b (hval i)
  set A' := d.line g v b (hval i+1)
  have first := (l.plays.model free g v b i
    (slopeTame G a s m (w.soft _))).first l (w.index_mod i lt)
      ((w.mild l b lt.le).bend (slopeSoft G a s m (w.soft _) (by rtrop)))
      (turn b (v i))
  have second := (l.plays.model free g v b i
    (lampTame G a s p)).second l (w.index_mod i lt) (pale a s p A)
      (turn b (v i))
  set H := hot G a s m (w.soft _)
  set K := hot G a r m (w.soft _)
  have k : G.res J * (((A + d.cell g v b i).bend H).energy - (A.bend K).energy) ≺ₐ[aim G] 1 :=
    through _ (w.small i)
      (raw_heat m (w.soft _) (w.soft _) lo p d _ (w.small i) (w.step i) A
        (ipair live i) (turn b (v i)))
      (l.tail _ _) first second
  have soft : H.Gentle (peak G) 1 := hotSoft _ _ _ _ _ (by rtrop)
  have join : A' ≈ᵣ[peak G] A + d.cell g v b i := (l.plays.line ..).step i
  have e := (join.bend soft).energy
    ((show A'.Mild (peak G) from (d.line_beam ..).fst.mild).bend soft)
  have m' : G.res J ≼ₐ[peak G] 1 ∧ aim G ≼ₐ[peak G] 1 := by rtrop
  xtrop only [e,k,m']

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
