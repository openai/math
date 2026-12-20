module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Potential

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

attribute [legal] Forest.leg Forest.ltLeg

namespace Guard
variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector} {f : v.Forest tile}
variable (g : Guard v f)

def warm (a) := a ∈ Set.range f.y ∧ g.charge a ≤ 1/4

private theorem safe {d : ℕ} (le : d ≤ 5) :
    (2 : G.R)^d / 1000 ≤ 1/4 := by
  apply (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) (by norm_num)).trans
  norm_num

theorem move {i : f.I} (lt : f.time i < iterCap) (cheap : g.charge (f.y i) ≤ 1/1000)
    {a} (m : Move (· ∈ Set.range tile) (f.y i) 5 a) :
    g.warm a := by
  have mem {d a} (w : Move (· ∈ Set.range tile) (f.y i) d a) (le : d ≤ 5) :
      a ∈ Set.range f.y := by
    obtain ⟨u,_,e⟩ := f.step i lt _ (w.mono le)
    exact ⟨u,e⟩
  suffices ∀ d a, Move (· ∈ Set.range tile) (f.y i) d a → d ≤ 5 →
      g.charge a ≤ 2 ^ d / 1000 from
    ⟨mem m le_rfl,(this _ _ m le_rfl).trans (safe le_rfl)⟩
  intro d a h le
  induction h with
  | read => simpa using cheap
  | token ha =>
    obtain ⟨j,rfl⟩ := ha
    rw [g.root]; positivity
  | inf l r x y | sup l r x y =>
    have k := Nat.le_of_succ_le le
    have a := mem (l.inf r) le
    have b := mem (l.sup r) le
    have c := g.compare (mem l k) (mem r k) a b
      (((x k).trans (safe k)).trans_lt (by norm_num))
      (((y k).trans (safe k)).trans_lt (by norm_num))
    rw [pow_succ]
    linarith only [c,x k,y k,g.nn a,g.nn b]

theorem warm_tight {a} (w : g.warm a) : v.Tight a :=
  g.tight w.1 (w.2.trans_lt (by norm_num))

theorem warm_compare {a b} (x : g.warm a) (y : g.warm b) (m : g.warm (a ⊓ b))
    (j : g.warm (a ⊔ b)) :
    g.charge (a ⊓ b) + g.charge (a ⊔ b) ≤ g.charge a + g.charge b :=
  g.compare x.1 y.1 m.1 j.1 (x.2.trans_lt (by norm_num)) (y.2.trans_lt (by norm_num))

theorem mass_est :
    ∃ μ : f.I → G.R, Legal μ ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ 1) ∧
      ∀ i, g.charge (f.y i) ≤ 1/4 → μ i = v.mass (f.y i) := by
  obtain ⟨c,r⟩ := g.leg.approxRes
  let x i := if c i < 1 / 2 then f.y i else v.south
  have t i : v.Tight (x i) := by
    unfold x; split
    · exact g.tight (Set.mem_range_self _) (by rtrop [r i])
    · exact v.tight_south
  refine ⟨fun i => v.mass (x i), ?_, fun _ => ⟨mass_nn .., mass_le ..⟩, fun i h => ?_⟩
  · change Legal (fun i => (v.send _ (t i)).dim / O.dim)
    legal
  · dsimp only
    rw [show x i = f.y i from ite_eq_left (by rtrop [r i])]

end Guard

namespace Forest
variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector} (f : v.Forest tile)

def bill (i : f.I) := G.res (f.time i) * rent G

theorem speed (i) : 0 ≤ (f.time i : ℝˢ) ∧ G.Mod (f.time i) := by
  have p : 0 ≤ (f.time i : ℝˢ) := by norm_cast; exact zero_le
  have e : (f.time i : ℝˢ) ≤ iterCap := by exact_mod_cast f.ltCap i
  trop [ (iter_props v.coarse).1 ]

theorem bill_leg : Legal f.bill := by
  change Legal (fun i => G.res' _ (f.speed i).2 * rent G)
  legal

theorem bill_nn (i) : 0 ≤ f.bill i :=
  mul_nonneg (by rtrop only [f.speed i]) (rent_nn v.coarse)

theorem bill_pay {i j} (e : f.time j = f.time i + 1) :
    f.bill j = f.bill i + rent G := by
  rw [bill,bill,e]
  push_cast
  simp [Scale.res_add (f.speed i).2 G.mod_one,add_mul]

theorem early {i} (h : f.bill i < fineRate G) : f.time i < iterCap := by
  apply (f.ltCap i).lt_of_ne
  intro e
  rw [bill,e,rent,mul_div_cancel₀ _ (iter_props v.coarse).2.ne'] at h
  exact lt_irrefl _ h

end Forest
end OAI.NumberTheory.RankCircuits.XTR.Vertical
