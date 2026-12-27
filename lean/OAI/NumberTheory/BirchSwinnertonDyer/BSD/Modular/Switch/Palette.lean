module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Classify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# Beacon identities and transfers

For the clear and indigo entries on the short list, two distinct
5-lines on the generic curve supply a parameter t satisfying
j = t³(t² + 5t + 40). For the amber entries we use the
[level-13 parameter](Prism.lean). These identities give nonconstant
points, which we then transfer along twists and small isogenies.
`Brief.ShortList.lit` collects the results.

For the earlier beacon construction, see the modules `Beacon` and
`Glow` in `OAI.NumberTheory.RankCircuits.XL.EC`. The amber calculation
uses the beam identity from `Lamp`. For independent derivations
of the parameters, compare `Lantern` for clear and indigo and `Rudder`
for the 13-parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Switch

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

include G

/-- Degree-5 parameter for j. Start with two degree-6 lifts a,b. -/
lemma quintic_aux {a b : K} (nb : b ≠ 0) (n : a ≠ b)
    (ha : G.D.j*a = (a^2+10*a+5)^3) (hb : G.D.j*b = (b^2+10*b+5)^3) :
    ∃ t, G.D.j = (t^2+5*t+40)*t^3 := by
  have nt : b ∉ G.k := by
    intro c
    splash [] marking (G.k,G.D.j,G.j_trans) [b := c] using [hb,nb]
  let w := (a^2+10*a+5)/(b^2+10*b+5)
  have e : a = b*w^3 := by
    splash [a,G.D.j,b] using [G.j_ne,ha,hb,nb]
  have q : (w^6-w)*b^2 + 10*(w^3-w)*b + 5*(1-w) = 0 := by
    have f : a^2+10*a+5 = w*(b^2+10*b+5) := by
      have g : b^2+10*b+5 ≠ 0 := by splash [G.D.j,b] using [G.j_ne,hb,nb]
      exact (div_mul_cancel₀ _ g).symm
    splash [a,b,w] using [e,f]
  have one : w ≠ 1 := by splash [a,b,w] using [e,n]
  have nw : w ∉ G.k := by
    intro c
    splash [] marking (G.k,b,G.trans b nt) [w := c] using [q,one]
  let d := (w-1)*(w^2+3*w+1)
  let z := ((w^6-w)*b + 5*(w^3-w))/d
  have sz : z^2 = 5*w := by
    splash [b] marking (G.k,w,G.trans w nw) [] using [q]
  let h := z*(z^4+5*z^3+15*z^2+25*z+25)
  have nz : z ∉ G.k := by
    intro c
    splash [] marking (G.k,w,G.trans w nw) [z := c] using [sz]
  have l : z*d = (w^6-w)*b + 5*(w^3-w) :=
    div_mul_cancel₀ _ (by splash [] marking (G.k,w,G.trans w nw) [])
  have m : b = 125/h := by
    splash [w,b] marking (G.k,z,G.trans z nz) [] using [sz,l]
  let t := (z^6+5*z^5+10*z^4+25*z^3+50*z^2+125*z+125)/h
  refine ⟨t, ?_⟩
  rw [m] at hb
  splash [G.D.j] marking (G.k,z,G.trans z nz) [] using [hb]

lemma quintic : ∃ t, Transcendental G.k t ∧ G.D.j = (t^2+5*t+40)*t^3 := by
  obtain ⟨a,b,_,_,_,_,s,v,n⟩ := G.pents
  obtain ⟨t,e⟩ := G.quintic_aux v.tne n s.j v.j
  refine ⟨t,G.trans t (fun c => ?_),e⟩
  splash [] marking (G.k,G.D.j,G.j_trans) [t := c] using [e]

lemma zero_lit : G.Lit 0 (-135/4) := by
  obtain ⟨t,nt,e⟩ := G.quintic
  obtain ⟨g,f⟩ := G.cube_j
  rw [e] at f
  let x := g/t
  refine ⟨x,t+5/2,?_,?_⟩
  · have q : x = g/t := rfl
    intro c
    splash [g] marking (G.k,t,nt) [x := c] using [q,f]
  · splash [g] marking (G.k,t,nt) [] using [f]

lemma indigo_lit : G.Lit 28485 (-838890) := by
  obtain ⟨t,nt,e⟩ := G.quintic
  have a := e
  rw [← mul_one G.D.j] at a
  have b : (G.D.j-1728)*1 = (t-3)*(t^2+4*t+24)^2 := by rw [e]; ring
  obtain ⟨x,c⟩ := G.cubic one_ne_zero a b
  let z := x-t-4
  let h := z^3+3*z^2-144*z
  have f : 3*z^2*t^2+h*t-3*z^3-36*z^2-144*z+1728 = 0 := by
    splash [x,t] using [c]
  have nz : z ∉ G.k := by
    intro m
    splash [] marking (G.k,t,nt) [z := m] using [f]
  let u := 864/z + 51
  refine ⟨u,864*(6*z^2*t+h)/z^3,?_,?_⟩
  · have q : u = 864/z+51 := rfl
    intro m
    splash [] marking (G.k,z,G.trans z nz) [u := m] using [q]
  · splash [t] marking (G.k,z,G.trans z nz) [] using [f]

/-! ### Explicit isogenies

We give the maps from Vélu, checking directly that each produces
a beacon on the target curve. Each has

  u=x+N(x)/H(x)²,  v=y du/dx

with H the monic kernel polynomial on x-coordinates.
-/

lemma indigo_3 : G.Lit (-317115) 82865430 := by
  obtain ⟨x,y,n,e⟩ := G.indigo_lit
  have nt := G.trans x n
  let h := x+45
  let N := 69120*x - 5736960
  let D := 14584320 - 69120*x
  let u := x+N/h^2
  refine ⟨u,y*(1+D/h^3),?_,?_⟩
  · intro c
    splash [] marking (G.k,x,nt) [u := c] using [show u = x+N/h^2 from rfl]
  · splash [y] marking (G.k,x,nt) [] using [e]

lemma indigo_5 : G.Lit (-4066875) (-3156806250) := by
  obtain ⟨x,y,n,e⟩ := G.indigo_lit
  have nt := G.trans x n
  let h := x^2 - 390*x + 17289
  let N := 819072*x^3 - 188023680*x^2 + 17087013504*x - 243369360000
  let D := -819072*x^4 + 56609280*x^3 - 8778233088*x^2 + 1135929899520*x + 105589275670656
  let u := x+N/h^2
  refine ⟨u,y*(1+D/h^3),?_,?_⟩
  · intro c
    splash [] marking (G.k,x,nt) [u := c] using [show u = x+N/h^2 from rfl]
  · splash [y] marking (G.k,x,nt) [] using [e]

lemma indigo_15 : G.Lit (-1366875) (-7258106250) := by
  obtain ⟨x,y,n,e⟩ := G.indigo_5
  have nt := G.trans x n
  let h := x+1125
  let N := -540000*x - 629100000
  let D := 540000*x + 650700000
  let u := x+N/h^2
  refine ⟨u,y*(1+D/h^3),?_,?_⟩
  · intro c
    splash [] marking (G.k,x,nt) [u := c] using [show u = x+N/h^2 from rfl]
  · splash [y] marking (G.k,x,nt) [] using [e]

lemma amber_5 (l : G.Lit 1716 (-83824)) : G.Lit (-185484) 31260944 := by
  obtain ⟨x,y,n,e⟩ := l
  have nt := G.trans x n
  let h := x^2 + 52*x - 1196
  let N := 37440*x^3 - 584064*x^2 - 8176896*x - 1346462208
  let D := -37440*x^4 + 3115008*x^3 - 109804032*x^2 + 7208128512*x + 149811637248
  let u := x+N/h^2
  refine ⟨u,y*(1+D/h^3),?_,?_⟩
  · intro c
    splash [] marking (G.k,x,nt) [u := c] using [show u = x+N/h^2 from rfl]
  · splash [y] marking (G.k,x,nt) [] using [e]

end Glass

namespace Brief

variable {S : Brief ℚ}

lemma Clear.lit (h : S.Clear) : S.Lit := by
  let D : Brief ℚ := ⟨0,-135/4,by norm_num⟩
  have l : D.Lit := by
    intro K _ _ G
    simpa [D] using G.zero_lit
  obtain ⟨a,r,n,b⟩ := h
  exact @Lit.twist D S (@l) r n (by simp [a,D]) b

private lemma via {z : ℚ} (e : S.j = z)
    (a b : ℚ) (d : 4*a^3+27*b^2 ≠ 0)
    (facts : z = 6912*a^3/(4*a^3+27*b^2) ∧ z ≠ 0 ∧ z ≠ 1728)
    (l : ∀ {K : Type} [Field K] [CharZero K] (G : Glass K), G.Lit a b) :
    S.Lit := by
  have h : (mk a b d).Lit := l
  have k : (mk a b d).j = z := facts.1.symm
  exact @Lit.of_j (mk a b d) S (@h) (e.trans k.symm) (k.trans_ne facts.2.1) (k.trans_ne facts.2.2)

lemma Indigo.lit (h : Indigo S.j) : S.Lit := by
  rcases h with e|e|e|e
  · refine via e (-317115) 82865430 (by norm_num) (by norm_num) fun G => ?_
    simpa using G.indigo_3
  · refine via e 28485 (-838890) (by norm_num) (by norm_num) fun G => ?_
    simpa using G.indigo_lit
  · refine via e (-4066875) (-3156806250) (by norm_num) (by norm_num) fun G => ?_
    simpa using G.indigo_5
  · refine via e (-1366875) (-7258106250) (by norm_num) (by norm_num) fun G => ?_
    simpa using G.indigo_15

lemma Amber.lit (h : Amber S.j)
    (l : ∀ {K : Type} [Field K] [CharZero K] (G : Glass K), G.Lit 1716 (-83824)) :
    S.Lit := by
  rcases h with e|e
  · refine via e 1716 (-83824) (by norm_num) (by norm_num) fun G => ?_
    simpa using l G
  · refine via e (-185484) 31260944 (by norm_num) (by norm_num) fun G => ?_
    simpa using G.amber_5 (l G)

end Brief


namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

include G

/-! ### Amber genesis

Mathematics following prior Lamp. -/

-- Parameter u corresponds to retaking the cubic with a different
-- coordinate, giving a quadratic over u.
lemma intermediary :
    ∃ u t s : K, u ∉ G.k ∧
      u^2*t^2-(u^3-4*u^2-4*u+1)*t+13*u = 0 ∧
      s^2 = t^2+6*t+13 ∧ s ≠ 0 := by
  obtain ⟨t,s,x,nt,h,e⟩ := Prism.packet G
  let w := x-(t^2+3*t+5)
  let u := t+4+4*w/(6+(t+1)*w)
  have r : u^2*t^2-(u^3-4*u^2-4*u+1)*t+13*u = 0 := by
    splash [x] marking (G.k,t,nt) [] using [e]
  refine ⟨u,t,s,fun c => ?_,r,h,?_⟩
  · splash [] marking (G.k,t,nt) [u := c] using [r]
  · splash [s] marking (G.k,t,nt) [] using [h]

-- Quartic-period constants.
lemma deep_root : ∃ d p : K, d^2 = 13 ∧ p^2 = -39-9*d := by
  obtain ⟨r,h⟩ := G.root_nat 6
  obtain ⟨z,k⟩ := G.roots 13 (by decide)
  let f (x : K) := x + x^3 + x^9
  refine ⟨-2*(f z+f (1/z))-1, (f z-f (1/z))*r, ?_⟩
  have a : (6:K) = r*r := h
  constructor <;> splash [r,z] using [a,k.pow_eq_one,k.ne_one (by decide)]

-- Completing the square across the two t branches gives
-- a quartic with root 1.
lemma amber_lit : G.Lit 1716 (-83824) := by
  obtain ⟨u,t,s,n,e,h,ns⟩ := G.intermediary
  obtain ⟨d,p,a,b⟩ := G.deep_root
  have nd : d ∈ G.k := G.mem_of_sq (by rw [a]; exact ofNat_mem ..)
  have tu := G.trans u n
  let c := u^3 + (d-4)*u^2 + ((5-d)*u-11+3*d)/2
  let w := (s*u^2 + d*(u-1)*(u^2+1)/s) / (u+(3+d)/2)
  have q : w^2 = (u-1)*c := by
    splash [s,t] marking (G.k,u,tu) [d := nd] using [a,e,h,ns]
  let x := -26 - 12*d*(u+1)/(u-1)
  refine ⟨x,24*d*p*w/(u-1)^2,fun m => ?_,?_⟩
  · splash [] marking (G.k,u,tu) [x := m,d := nd]
      using [a, show x = -26 - 12*d*(u+1)/(u-1) from rfl]
  · splash [w,p] marking (G.k,u,tu) [d := nd] using [a,b,q]

end Glass

lemma Brief.ShortList.lit {S : Brief ℚ} (s : S.ShortList) : S.Lit := by
  rcases s with h|h|h
  · exact Brief.Clear.lit h
  · exact Brief.Amber.lit h Glass.amber_lit
  · exact Brief.Indigo.lit h

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
