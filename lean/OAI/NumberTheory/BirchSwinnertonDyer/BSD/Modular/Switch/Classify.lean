module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea.Quad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# Simultaneous exceptions: the short list
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset

namespace BSD.Modular.Switch

namespace Brief

variable {K : Type*} [Field K]

def Amber (j : K) :=
  j = 1331/8 ∨ j = -1680914269/32768

def Indigo (j : K) :=
  j = -121945/32 ∨ j = 46969655/32768 ∨ j = -349938025/8 ∨ j = -25/2

lemma amber_map_iff {L : Type*} [Field L] (f : K →+* L) (j : K) :
    Amber (f j) ↔ Amber j := by
  simp only [Amber,← map_ofNat f,← map_neg,← map_div₀,f.injective.eq_iff]

lemma indigo_map_iff {L : Type*} [Field L] (f : K →+* L) (j : K) :
    Indigo (f j) ↔ Indigo j := by
  simp only [Indigo,← map_ofNat f,← map_neg,← map_div₀,f.injective.eq_iff]

def Clear (S : Brief ℚ) :=
  S.a = 0 ∧ ∃ r : ℚ, r ≠ 0 ∧ S.b = r^3 * (-135/4)

def ShortList (S : Brief ℚ) :=
  S.Clear ∨ Amber S.j ∨ Indigo S.j

def Small (S : Brief ℚ) := (∃ x, S.Flex x) ∨ ∃ s d, S.Coral s d

end Brief

namespace Sea.Five

open Brief

variable {K : Type*} [Field K] [CharZero K] (F : Five K)
include F

local notation "ι" => (algebraMap ℚ K)
variable {S : Brief ℚ} {t s v : K}

lemma cube (b : ℚ) (n : b ≠ 0) {x : K} (e : x^3 = ι b) :
    ∃ r : ℚ, r^3 = b := by
  have g : (F.σ x)^3 = ι b := by
    rw [← map_pow,e,eq_ratCast,map_ratCast]
  obtain ⟨a,ea⟩ := F.fixed (x*F.σ x) (by rw [map_mul,F.twice,mul_comm])
  have c : a^3 = b*b := (ι).injective (by rw [map_pow,map_mul,ea,mul_pow,e,g])
  exact ⟨b/a, by splash [a,b] using [c,n]⟩

lemma clear (p : (S.cast K).Pent t s v) (hj : S.j = 0) :
    S.Clear := by
  have z : S.a = 0 := by splash [S.a,S.b] using [S.hΔ, hj]
  have n : S.b/(-135/4) ≠ 0 := by splash [S.a,S.b] using [z,S.hΔ]
  have x : (S.cast K).a = 0 := by rw [map_a,z,map_zero]
  have k : (s*((t+5)/20-1/6))^3 = ι (S.b/(-135/4)) := by
    rw [map_div₀,map_div₀,map_neg,map_ofNat,map_ofNat,← map_b]
    splash [(S.cast K).a,(S.cast K).b,s,v,t] using [x,p.vne,p.srel,p.arel,p.brel]
  obtain ⟨r,e⟩ := F.cube _ n k
  refine ⟨z,r,?_,?_⟩ <;> splash [S.b,r] using [n,e]

lemma flip_sqrt {x : K} (h : x^2 = 5) : F.σ x = -x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans F.sq.symm) with rfl|rfl
  · exact F.neg
  · rw [map_neg,F.neg]

lemma quartic {u y g : K} (fix : F.σ g = g)
    (gu : g*u = u^6+10*u^3+5)
    (hy : y^2 = u^4+2*u^3-u^2+10*u+25) :
    u = -2 ∨ u = -5/2 := by
  obtain ⟨x,h,k⟩ := sea_of_quartic hy
  have list : (u = -2 ∨ u = -5/2) ∨ u^2 = 5 ∨ (2*u+5)^2 = 5 := by
    have n : u ≠ 0 := by splash [g,u] using [gu]
    rcases k with e|⟨X,Y,q,r⟩
    · splash [x,u] using [e,h,n]
    · rcases F.coarse q r with rfl|rfl|rfl|rfl|rfl <;> splash [x,u] using [r,h,n]
  have gu' := congrArg F.σ gu
  simp only [map_add,map_mul,map_ofNat,map_pow,fix] at gu'
  rcases list with l|l|l
  · exact l
  · exfalso
    splash [F.σ u,g,u] using [gu,gu',l,F.flip_sqrt l]
  · exfalso
    have e := F.flip_sqrt l
    rw [map_add,map_mul,map_ofNat,map_ofNat] at e
    splash [F.σ u,g,u] using [gu,gu',l,e]

lemma amber {a b : ℚ} (c : S.Coral a b)
    (p : (S.cast K).Pent t s v) (n : S.j ≠ 0) :
    Amber S.j := by
  obtain ⟨g,cube,h,e⟩ := c.g
  have a₀ : (ι g)^3 = (S.cast K).j := by rw [map_j,← map_pow,cube]
  have a₁ := congrArg ι e
  simp only [map_add,map_mul,map_ofNat,map_pow] at a₁
  have ng : g ≠ 0 := by rintro rfl; exact n (by rw [← cube]; norm_num)
  have nh : h ≠ 0 := by rintro rfl; nlinarith [sq_nonneg (g+6)]
  obtain ⟨u,y,-,gu,hy⟩ := p.quartic a₀ a₁
    ((map_ne_zero _).mpr ng) ((map_ne_zero _).mpr nh)
  rw [← cube, ← amber_map_iff ι, map_pow]
  unfold Amber
  rcases F.quartic (by rw [eq_ratCast,map_ratCast]) gu hy with rfl|rfl <;>
    splash [ι g] using [gu]

lemma no_dye {x y j r : K} (nj : j ≠ 0) (fix : F.σ j = j)
    (eq : j*t = (t^2+10*t+5)^3)
    (h : y^2 = x*(x+16)*(x+25)) (n : x+16 ≠ 0)
    (e : t = -(3*x^2+148*x+1600+(x+12)*y)/(8*(x+16)))
    (s : F.Split r) (hx : x = -10+6*r ∨ x = 50-30*r) :
    False := by
  have q : (8*(x+16)*t + 3*x^2+148*x+1600)^2 = (x+12)^2*x*(x+16)*(x+25) := by
    splash [t,y,x] using [h,n,e]
  have eq' := congrArg F.σ eq
  simp only [map_mul,map_add,map_pow,fix,map_ofNat] at eq'
  rcases hx with rfl|rfl
  · have q' := congrArg F.σ q
    simp only [map_mul,map_add,map_pow,map_neg,map_ofNat,s.2] at q'
    splash [t,F.σ t,j,r] using [s.1,q,q',eq,eq',nj]
  · have q' := congrArg F.σ q
    simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,s.2] at q'
    splash [t,F.σ t,j,r] using [s.1,q,q',eq,eq',nj]

lemma indigo_of_table {x y j : K} (nj : j ≠ 0) (fix : F.σ j = j)
    (eq : j*t = (t^2+10*t+5)^3)
    (h : y^2 = x*(x+16)*(x+25)) (n : x+16 ≠ 0)
    (e : t = -(3*x^2+148*x+1600+(x+12)*y)/(8*(x+16))) :
    Indigo j := by
  rcases F.classify h with hx|hx|⟨r,s,hx⟩
  · rcases hx with rfl|rfl|rfl <;> unfold Indigo <;> splash [j,t,y] using [eq,h,n,e]
  · rcases hx with rfl|rfl <;> unfold Indigo <;> splash [j,t,y] using [eq,h,n,e]
  · exact (F.no_dye nj fix eq h n e s hx).elim

lemma indigo {a : ℚ} (f : S.Flex a)
    (p : (S.cast K).Pent t s v) (n : S.j ≠ 0) :
    Indigo S.j := by
  obtain ⟨x,y,h,m,e⟩ := ((S.flex_map_iff ι a).mpr f).sea p
  have j := p.j
  rw [map_j] at j
  apply (indigo_map_iff ι _).mp
  exact F.indigo_of_table ((map_ne_zero _).mpr n) (by rw [eq_ratCast,map_ratCast]) j h m e

lemma shortList (a : S.Small) (p : (S.cast K).Pent t s v) : S.ShortList := by
  by_cases n : S.j = 0
  · exact .inl (F.clear p n)
  right
  rcases a with ⟨x,h⟩|⟨x,y,h⟩
  · exact .inr (F.indigo h p n)
  · exact .inl (F.amber h p n)

end Sea.Five

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
