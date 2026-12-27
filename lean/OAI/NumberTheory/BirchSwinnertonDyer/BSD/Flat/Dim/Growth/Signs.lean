module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Poly
import Mathlib.Tactic.Positivity

/-! Scalar sign helper for `grow`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth

namespace P

public section

@[expose] def Sign (s : Bool) (x : ℚ) : Prop := if s then 0 < x else 0 ≤ x

lemma spos (n : ℤ) (d : ℕ) (h : decide (0 < n) = true) : Sign true (num n d) := by
  have := of_decide_eq_true h
  change 0 < _
  unfold num
  positivity

lemma szero : Sign false (num 0 0) := by rw [num_zero]; exact le_rfl

lemma weaken (x : ℚ) (h : Sign true x) : Sign false x := le_of_lt h

-- subtract multiple of a row
lemma step (s t : Bool) (p q k y r : ℚ)
    (hk : Sign true k) (hy : k*q=y) (hr : p-y=r)
    (h : Sign s q) (l : Sign t r) : Sign (s || t) p := by
  rw [sub_eq_iff_eq_add.mp hr, ← hy]
  change 0 < k at hk
  cases s <;> cases t <;> simp [Sign] at *
  · exact add_nonneg l (mul_nonneg hk.le h)
  · exact add_pos_of_pos_of_nonneg l (mul_nonneg hk.le h)
  · exact add_pos_of_nonneg_of_pos l (mul_pos hk h)
  · exact add_pos l (mul_pos hk h)

lemma prodSign (s t : Bool) (x y p : ℚ) (he : x*y=p)
    (h : Sign s x) (k : Sign t y) : Sign (s && t) p := by
  rw [← he]; cases s <;> cases t <;> simp [Sign] at * <;> positivity

end
end P

public meta section

open Lean

/-- Proof of positivity (strict or weak) of a polynomial. -/
structure Row where
  p : Poly
  strict : Bool
  proof : Expr
  deriving Inhabited

def Row.weaken (r : Row) : Expr :=
  if r.strict then call ``P.weaken #[r.p.e, r.proof] else r.proof

structure Signs where
  rows : Std.HashMap Poly Row := {}
  index : Std.HashMap (Mon × Bool) (List Row) := {}
  cache : Std.HashMap (Poly × Bool) (Option Row) := {}
  deriving Inhabited

def Signs.add (r : Row) (s : Signs) : Signs :=
  let known := s.rows[r.p]?.any (fun a => a.strict || !r.strict)
  if known || !r.p.reasonable then s else
  let index := r.p.terms.foldl (init := s.index) fun i (c,m) =>
    let k := (m, decide (0 < c))
    i.insert k (r :: (i.getD k []))
  -- Caches of *failed* solves can lose completeness for later queries,
  -- but clearing on each insertion is expensive and new atoms rarely help.
  { s with rows := s.rows.insert r.p r, index }

def posNum (v : Rat) : Expr :=
  call ``P.spos (numArgs v ++ #[boolProof])

namespace Signs

private structure SearchState where
  fuel : Nat
  cache : Std.HashMap (Poly × Bool) (Option Row)

private abbrev M := StateRefT SearchState CoreM

/-- Divide terms containing x by x. -/
private def factorPart (p : Poly) (x : Var) : Poly :=
  p.terms.foldr (init := 0) fun (c,m) q =>
    if !m.xs.contains x then q else
    match (m.xs.erase x).reverse with
    | [] => .cn c  -- if singleton, no later term contained x
    | y :: ys =>
      let m := ys.foldl (init := (⟨[y],y.e⟩ : Mon)) fun z a => Poly.consMon a z
      Poly.cons c m q

private partial def search (s : Signs) (p : Poly) (strict : Bool) : M (Option Row) := do
  if let some r := s.rows[p]? then
    if !strict || r.strict then return some r
  let key := (p,strict)
  if let some r := (← get).cache[key]? then return r
  let .tm c m _ _ := p | do
    if p.constant > 0 then return some ⟨p,true,posNum p.constant⟩
    if p.constant == 0 && !strict then return some ⟨p,false,mkConst ``P.szero⟩
    return none

  Core.checkSystem "grow signs"
  if (← get).fuel == 0 || !p.reasonable then return none
  modify fun t => { t with fuel := t.fuel - 1, cache := t.cache.insert key none }

  let useRow (r : Row) (k : Rat) : M (Option Row) := do
    if (← get).fuel == 0 then return none
    modify fun t => { t with fuel := t.fuel - 1 }
    let (y,hy) := Poly.scale k r.p
    let (z,hz) := p.sub y
    let some t ← search s z (strict && !r.strict) | return none
    let pf := call ``P.step #[toExpr r.strict, toExpr t.strict, p.e, r.p.e,
                                num k, y.e, z.e, posNum k, hy, hz, r.proof, t.proof]
    return some ⟨p, r.strict || t.strict, pf⟩
  let result ← (do
    let rows := s.index.getD (m, decide (0 < c)) []
    -- try strictly reducing rows first (strict sign if possible)
    for reducing in [true,false] do
      if !reducing && m.xs.length > 1 then
        for x in m.xs.eraseDups do
          if (← get).fuel == 0 then break
          let q := (Poly.ofVar x).1
          for t in (if strict then [true,false] else [false]) do
            let some r ← search s q t | continue
            let some v ← search s (factorPart p x) t | continue
            let (u,e) := r.p.mul v.p
            let pf := call ``P.prodSign #[toExpr r.strict, toExpr v.strict, q.e, v.p.e,
                                            u.e, e, r.proof,v.proof]
            if let some a ← useRow ⟨u, r.strict && v.strict, pf⟩ 1 then return some a
      for stronger in [true,false] do
        if stronger && !strict then continue
        for r in rows do
          if (← get).fuel == 0 then break
          let .tm _ mr _ _ := r.p | continue
          unless (mr == m) == reducing && (!strict || stronger == r.strict) do continue
          if let some a ← useRow r (c/r.p.coeff m) then return some a
    return none : M _)
  modify fun t => { t with cache := t.cache.insert key result }
  return result

def lookup (s : Signs) (p : Poly) (strict : Bool) : CoreM (Option Expr × Signs) := do
  let (r,t) ← (search s p strict).run { fuel := 64, cache := s.cache }
  return (r.map (fun v => if strict then v.proof else v.weaken), { s with cache := t.cache })

end Signs
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth
