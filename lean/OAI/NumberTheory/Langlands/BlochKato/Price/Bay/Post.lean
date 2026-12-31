module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Charge

/-!
# Transport of strict ticket assignments
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

section

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

variable {K : Type} [CommRing K] [Algebra O K]
variable {s : Set ℝ} {P : Pre O K s} {m : Mirror A}

variable {K' : Type} [CommRing K'] [Algebra O K']
variable {t : Set ℝ} {P' : Pre O K' t}

/-- Coupon base-ring change allowed. -/
structure Post (P : Pre O K s) (P' : Pre O K' t) where
  incl : s ⊆ t
  site (i) : (P.S i).Hom (P'.S (Set.inclusion incl i))
  map : P.V → P'.V
  add (x y) : map (x+y) = map x + map y
  smul (c : O) (x) : map (algebraMap O K c • x) = algebraMap O K' c • map x
  unit : map P.u = P'.u
  prod (x y) : map (P.t x y) = P'.t (map x) (map y)
  act (i a x) : map (P.act i a x) = P'.act _ (site i a) (map x)
  outside {i : t} : i.val ∉ s → ∀ x, P'.act i (P'.S i).e (map x) = map x

namespace Post

def of_hom {P' : Pre O K t} (g : P.Hom P') : Post P P' :=
  ⟨g.incl,g.site,g.map,map_add g.map,fun _ => map_smul _ _,g.u,g.t,g.act,g.outside⟩

variable (f : Post P P')

abbrev at_ := Set.inclusion f.incl

lemma lives {u : Set ℝ} {x} (h : P.Lives u x) : P'.Lives u (f.map x) := by
  intro j hj
  by_cases mem : j.val ∈ s
  · let i : s := ⟨j.val,mem⟩
    change P'.act (f.at_ i) (P'.S (f.at_ i)).e _ = _
    rw [← (f.site i).e, ← f.act,h i hj]
  exact f.outside mem x

open scoped Classical in
def carry {X : Type} (v : ∀ i, X → (P.S i).R) (j : t) (x : X) : (P'.S j).R :=
  if h : j.val ∈ s then f.site ⟨_,h⟩ (v _ x) else 0

lemma carry_at {X : Type} (v : ∀ i, X → (P.S i).R) (i : s) :
    f.carry v (f.at_ i) = fun x => f.site i (v i x) := by
  funext x
  rw [carry,dite_eq_left (show (f.at_ i).val ∈ s from i.2)]

def line (L : Line m P) : Line m P' where
  leave := f.carry L.leave
  arrive := f.carry L.arrive
  tie := f.carry L.tie
  ticket i j x := f.map (L.ticket i j x)

variable {L : Line m P} {i j l : s}

lemma ticket (x) :
    (f.line L).ticket (f.at_ i) (f.at_ j) x = f.map (L.ticket i j x) := rfl

lemma leave : (f.line L).leave (f.at_ i) = fun x => f.site i (L.leave i x) := f.carry_at _ _

lemma arrive : (f.line L).arrive (f.at_ i) = fun x => f.site i (L.arrive i x) := f.carry_at _ _

lemma tie : (f.line L).tie (f.at_ i) = fun x => f.site i (L.tie i x) := f.carry_at _ _

lemma pair (h : L.Pair i j) : (f.line L).Pair (f.at_ i) (f.at_ j) where
  leave := by rw [leave]; exact h.leave.trans (Strict.of_hom _)
  arrive := by rw [arrive]; exact h.arrive.trans (Strict.of_hom _)
  unit := by rw [ticket,h.unit,f.unit]
  t _ _ := by rw [ticket,h.t,f.prod]; rfl
  add _ _ := by rw [ticket,h.add,f.add]; rfl
  smul _ _ := by rw [ticket,h.smul,f.smul]; rfl
  put _ _ := by rw [ticket,leave,← f.act,h.put]; rfl
  get _ _ := by rw [ticket,arrive,← f.act,h.get]; rfl
  lives a := f.lives (h.lives a)

lemma trio (h : L.Trio i j l) : (f.line L).Trio (f.at_ i) (f.at_ j) (f.at_ l) where
  left _ := by rw [tie,← (f.site j).e,← (f.site j).mul,h.left]
  right hp := by rw [tie,arrive,leave,← (f.site j).t,← (f.site j).mul,h.right hp]
  cap hp := by rw [leave,arrive,tie,ticket,ticket,← f.prod,← f.act,← f.act,← f.act,h.cap hp]; rfl

variable {q : Charge P} {q' : Charge P'} {w : Weight A} {a b : ℝ}

lemma prices (hb : 0 ≤ b) (e : ∀ x, q'.h (f.map x) = q.h x ^ b) (h : L.Prices q w a i j) :
    (f.line L).Prices q' w (a*b) (f.at_ i) (f.at_ j) where
  bound x := by
    rw [ticket,e,mul_right_comm a,Real.rpow_mul (w.r x).coe_nonneg]
    exact Real.rpow_le_rpow (q.nn _) (h.bound x) hb
  exact {p} hp := by
    rw [ticket,e,h.exact hp,mul_right_comm a b,← Real.rpow_mul (w.r p).coe_nonneg]
  whole hi hj x := by rw [ticket,e,h.whole hi hj,← Real.rpow_mul (w.r x).coe_nonneg]

lemma prices_preserve (e : ∀ x, q'.h (f.map x) = q.h x) (h : L.Prices q w a i j) :
    (f.line L).Prices q' w a (f.at_ i) (f.at_ j) := by
  rw [← mul_one a]
  exact f.prices zero_le_one (fun _ => by rw [e,Real.rpow_one]) h

end Post

namespace Line

/-- Homogeneity on coupons from its value on the unit. -/
lemma scalar (q : Charge P) (a : K) (x : P.V) :
    q.h (a • x) = q.h (a • P.u) * q.h x := by
  rw [← q.prod,map_smul,LinearMap.smul_apply,← map_smul,q.prod,q.unit,one_mul]

lemma scalar_of_paid (hs : Stops s) {L : Line m P} (good : L.Good)
    {q : Charge P} {w : Weight A} (paid : L.Paid q w 1) (a : O) (x) :
    q.h (algebraMap O K a • x) = (w.r (a • A.e) : ℝ) * q.h x := by
  let i : s := ⟨0,hs.zero⟩
  let j : s := ⟨1,hs.one⟩
  have e : i < j := show (0:ℝ) < 1 from zero_lt_one
  have pair := good.pair e
  rw [scalar, ← pair.unit, ← pair.smul, (paid e).whole rfl rfl, Real.rpow_one]

end Line

end

namespace Drift

variable {k : Type} [NormedField k] [IsUltrametricDist k]
variable {A : Site (o k)} {m : Mirror A} {s : Set ℝ} {w : Weight A} {b : ℝ}

/-- Geometry input: widths are bounded by total width when there is
a correctly priced edge. -/
structure WidthControl (m : Mirror A) (w : Weight A) (b : ℝ) (s : Set ℝ) : Prop where
  pair (C : Room k s) (L : Line m C.toPre) {i j : s} : i < j →
    L.Pair i j → L.Prices C.charge w b i j → C.width {i.val,j.val} ≤ b
  single (C : Room k s) (i : s) : C.width {i.val} ≤ b

def Sends (m : Mirror A) (w : Weight A) (b : ℝ) (s : Set ℝ) :=
  ∃ (C : Room k s) (L : Line m C.toPre), L.Good ∧ L.Paid C.charge w b
