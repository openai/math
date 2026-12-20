module
public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C08.Pose.Root
public import OAI.NumberTheory.BSD.C08.Replace.Estimates
import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.C08.Replace.Miss
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Replace
open ShaFiniteness Stage Obj Function HeckeWeil.AR AC

variable {A : AC} {pr : Set Nat.Primes}

/-- Width shifted vertex. -/
abbrev move (c : ℝ) (v : RV) : RV := ⟨v.row, v.w + c⟩

@[implicit_reducible]
def step (c : ℝ) : {u v : RV} → REdge pr u v → REdge pr (move c u) (move c v)
  | _, _, .rad a e => .rad a ⟨e.p, add_le_add_left e.le c⟩
  | _, _, .eval B w => .eval B (w+c)
  | _, _, .res h w => .res h (w+c)

/-- Pose relation from an ambient diagram X to replacement Y.
All widths shift by c and every map on Y descends from X. -/
structure Frame (X Y : RDiag A pr) (c : ℝ) where
  pose (v : RV) : (X.obj (move c v)).Pose (Y.obj v)
  desc {u v} (e : REdge pr u v) :
    (pose u).Desc (pose v) (X.map (step c e)) (Y.map e)

namespace Frame

variable {X Y : RDiag A pr} {c : ℝ} (F : Frame X Y c)

abbrev tape (w : ℝ) : (X.tape (w+c)).Pose (Y.tape w) :=
  F.pose (.tape w)

abbrev slot (B : Box) (w : ℝ) : (X.slot B (w+c)).Pose (Y.slot B w) :=
  F.pose (.slot B w)

theorem rad (r) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (F.pose ⟨r,a⟩).Desc (F.pose ⟨r,b⟩)
      ((X.row r).rad p (add_le_add_left h c)) ((Y.row r).rad p h) :=
  F.desc (.rad r ⟨p,h⟩)

theorem trad (p : pr) {a b : ℝ} (h : a ≤ b) :
    (F.tape a).Desc (F.tape b) (X.trad p (add_le_add_left h c)) (Y.trad p h) :=
  F.rad none p h

theorem srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (F.slot B a).Desc (F.slot B b)
      (X.srad B p (add_le_add_left h c)) (Y.srad B p h) :=
  F.rad (some B) p h

theorem eval (B : Box) (w : ℝ) :
    (F.tape w).Desc (F.slot B w) (X.eval B (w+c)) (Y.eval B w) :=
  F.desc (.eval B w)

theorem res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (F.slot B w).Desc (F.slot C w) (X.res h (w+c)) (Y.res h w) :=
  F.desc (.res h w)

private theorem commute {W X U V : A.Bundle} {P : W.Pose X} {Q : U.Pose V}
    {f g} (h : P.Desc Q f g) {f' g'} (h' : P.Desc Q f' g') (e : f = f') : g = g' :=
  h.unique (e ▸ h')

include F in
theorem radLaw {r} (hx : (X.row r).RadLaw) : (Y.row r).RadLaw where
  rad_id p a := commute (F.rad r p _) (.id _) (hx.rad_id p (a+c))
  rad_comp p _ _ _ hab hbc := commute
    ((F.rad r p hbc).comp (F.rad r p hab)) (F.rad r p _) (hx.rad_comp _ _ _)
  rad_comm p q _ _ _ _ hab hbd hac hcd he := commute
    ((F.rad r q hbd).comp (F.rad r p hab)) ((F.rad r p hcd).comp (F.rad r q hac))
    (hx.rad_comm p q _ _ _ _ (by simpa using he))

include F in
theorem law (hx : X.RLaw) : Y.RLaw where
  tape_law := F.radLaw hx.tape_law
  slot_law B := F.radLaw (hx.slot_law B)
  res_id _ w := commute (F.res _ w) (.id _) (hx.res_id _ _)
  res_comp h h' w := commute ((F.res h w).comp (F.res h' w)) (F.res _ _) (hx.res_comp ..)
  res_eval h w := commute ((F.res h w).comp (F.eval _ w)) (F.eval _ w) (hx.res_eval ..)
  res_rad h p _ _ hab := commute
    ((F.res h _).comp (F.srad _ p hab)) ((F.srad _ p hab).comp (F.res h _))
    (hx.res_rad ..)
  eval_rad B p _ _ h := commute
    ((F.eval B _).comp (F.trad p h)) ((F.srad B p h).comp (F.eval B _))
    (hx.eval_rad ..)

structure Top (r z : ℝ) (L : Law) : Prop where
  nonneg : 0 ≤ r
  rho : X.rho = r * z
  clear (w : ℝ) : (X.tape (w+c)).Clear (F.tape w).hi
  comap (p : pr) {a b : ℝ} (h : a ≤ b) :
    (X.trad p (add_le_add_left h c)).fiber.comap (F.tape b).hi = (F.tape a).hi
  tape_len (w : ℝ) :
    len (F.tape w).hi = r * L.call (-(w+c))
  slot_len (B : Box) (w : ℝ) :
    len (F.slot B w).hi = r * B.m * L.mass
  eval_len (B : Box) (w : ℝ) :
    len ((X.eval B (w+c)).fiber.map (F.tape w).hi) =
      r * (L.call (-(w+c)) - L.call (-(w+c - B.m)))

namespace Top

variable {F} {r z : ℝ} {L : Law} (h : F.Top r z L)
include h

theorem eval_miss (B : Box) (w : ℝ) :
    (Y.slot B w).rank - len (Y.eval B w).fiber.range ≤
      r * (L.put (-(w-B.m+c)) - L.put (-(w+c))) := by
  refine (F.eval B w).fiber.miss_le.trans ?_
  rw [Bundle.Pose.fiber_hi, Bundle.Pose.fiber_hi, h.slot_len, h.eval_len,
    sub_add_eq_add_sub]

  have d := dt_diff L r z (w+c-B.m) B.m
  rw [add_sub_cancel] at d
  cash only [d] unfold [dt, ds]

variable [A.Tensor] {V : PlaceEnv A pr}

theorem deficit_tape (hx : X.Pre V) (w : ℝ) (hw : 0 ≤ w + c) :
    (X.tape (w+c)).rank - len (F.tape w).hi = dt L r z (w+c) := by
  rw [hx.tape_rank, max_eq_left hw, h.rho, h.tape_len]
  unfold dt
  ring

theorem deficit_slot (hx : X.Pre V) (B : Box) (w : ℝ) :
    (X.slot B (w+c)).rank - len (F.slot B w).hi = ds L r z B.m := by
  rw [hx.slot_rank, h.rho, h.slot_len]
  unfold ds
  ring

omit h [A.Tensor] in
private theorem surjective_fiber_desc {D E K : A.Bundle} {f : D ⟶ᵦ K} {g : E ⟶ᵦ K}
    (hs : Surjective (f.obj.desc g.obj)) : Surjective (f.fiber.desc g.fiber) :=
  ((f ∘ᵦ D.fst E) + (g ∘ᵦ D.snd E)).surjective_fiber hs

variable {p q : pr}

omit h in
private theorem epi (hx : X.Pre V) (hne : p ≠ q) {u v t : ℝ}
    (hu : u ≤ t) (hv : v ≤ t) (hs : t ≤ u + v) :
    Surjective ((X.trad p hu).fiber.desc (X.trad q hv).fiber) := by
  let v₀ := t - u
  have hv₀ : v₀ ≤ v := by dsimp [v₀]; cash
  have e : u + v₀ = t := by dsimp [v₀]; cash
  have split : Surjective ((X.trad p hu).fiber.desc (X.trad q (hv₀.trans hv)).fiber) :=
    surjective_fiber_desc (hx.tape_ok.split hne (by cash) (by cash) e).2
  have comp : (X.trad q hv).fiber.comp (X.trad q hv₀).fiber =
      (X.trad q (hv₀.trans hv)).fiber :=
    congrArg Bundle.Hom.fiber (hx.tape_law.rad_comp q hv₀ hv)
  intro c
  obtain ⟨ab,rfl⟩ := split c
  exact ⟨(ab.1,(X.trad q hv₀).fiber ab.2),
    congrArg (fun k => (X.trad p hu).fiber ab.1 + k ab.2) comp⟩

/-- Defect of two-prime splitting (complementary radices). -/
theorem split_miss (hx : X.Pre V) (hne : p ≠ q) (hc : 0 ≤ c)
    {a b w : ℝ} (ha : a ≤ w) (hb : b ≤ w) (e : a + b = w) :
    (Y.tape w).rank - len ((Y.trad p ha).fiber.desc (Y.trad q hb).fiber).range ≤
      r * L.put (-c) := by
  have a0 : 0 ≤ a := by cash
  have b0 : 0 ≤ b := by cash
  have ac := add_le_add_left a0 c
  have bc := add_le_add_left b0 c
  have aw := add_le_add_left ha c
  have bw := add_le_add_left hb c
  let u := (X.trad p aw).fiber
  let v := (X.trad q bw).fiber
  let i := (X.trad q ac).fiber
  let j := (X.trad p bc).fiber
  let g := i.prod (-j)
  have sq : u.comp i = v.comp j :=
    congrArg Bundle.Hom.fiber (hx.tape_law.rad_comm q p ac aw bc bw (by cash))
  have kg : (u.desc v).comp g = 0 := by
    ext x
    change u.comp i x + v (-(j x)) = 0
    rw [map_neg, sq]
    exact add_neg_cancel _
  let P := (F.tape a).fiber.prod (F.tape b).fiber

  have gi : g.comap P.hi ≤ (F.tape 0).hi := by
    rw [← h.comap q a0, Pose.prod_hi]
    exact fun _ hx => hx.1
  have d : P.Desc (F.tape w).fiber (u.desc v)
      ((Y.trad p ha).fiber.desc (Y.trad q hb).fiber) :=
    ((F.trad p ha).fiber.comp (.fst ..)).add
      ((F.trad q hb).fiber.comp (.snd ..))
  refine (d.miss_le_of_rad (epi hx hne aw bw (by cash)) g kg).trans ?_
  refine (sub_le_sub le_rfl (sub_le_sub_left (len_mono gi) _)).trans ?_
  rw [Pose.prod_hi, Cut.len_prod, vol_prod, add_sub_add_comm]
  have sf (t) (ht : 0 ≤ t+c) :
      (X.tape (t+c)).fiber.vol - len (F.tape t).hi = dt L r z (t+c) :=
    h.deficit_tape hx _ ht
  simp only [Bundle.Pose.fiber_hi]
  rw [sf a (by cash), sf b (by cash), sf w (by cash), sf 0 (by cash), zero_add, ← e]
  exact split_defect L h.nonneg _ _ _ _ a0

end Top
end Frame
end OAI.NumberTheory.BSD.C08.Replace
