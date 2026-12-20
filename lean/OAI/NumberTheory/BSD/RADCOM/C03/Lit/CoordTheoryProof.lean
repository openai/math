module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Install
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Comp
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistPlace
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Extend
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR Budget

variable {W V : Coh}

/-! ## Through density -/

private lemma install_dense [W.Core] [W.Dense] [W.TorComplete] (L : W.Lit ⊤) :
    ∃ d : W.CoordsData, let := d.coords; W.lit = L := by
  let h : W.HereData := {
    places := fun r => (L.rpPlace r).extend
    weight := L.rpPlace_weight
    extended := fun r => (L.rpPlace r).extended_extend
    coprime := L.rpPlace_coprime
  }
  let := h.here
  obtain ⟨d,hd⟩ := L.install (fun r t => (L.rpPlace_line r t).symm)
  exact ⟨⟨h,d⟩,hd⟩

private lemma map_here [W.Here] [V.Here] [W.Dense] (F : W.Map V)
    (h : ∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) :
    F.Here where
  places r := Map.Places.specPlaces ⟨h r⟩ (W.extended r) (V.extended r)

private lemma push_here [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : V.HereData, let := d.here; F.Here := by
  let v (r : RP) := (F.pushPlace (W.place r)).extend
  have p (r) : F.Places (W.place r) (v r) := ⟨fun _ => rfl⟩
  let d : V.HereData := {
    places := v
    weight := fun r => (p r).weight.trans (W.place_weight r)
    extended := fun _ => Place.extended_extend _
    coprime := fun ne => (p _).coprime (p _) (W.coprime ne)
  }
  let := d.here
  exact ⟨d, map_here F.toMap (fun _ _ => rfl)⟩

variable [W.Core] [V.Core] (F : W.Strong V) {g : Ground}

/-! ## Pushforward -/

private lemma len_arr (f : W.G.Arr) : len (F.g.arr f) = len f := by
  rw [← Arr.len_im, ← F.g.cut_imT]
  exact F.len_cut f.im_le_full

private lemma cover_iff {A B} (a : W.Below A 1) (b : W.Below B 1) :
    ((W.incl A 1).im ⊔ (W.incl B 1).im = (1 : W.C.Ob).full) ↔
    ((V.incl (F.c.ob A) 1).im ⊔ (V.incl (F.c.ob B) 1).im = (1 : V.C.Ob).full) := by
  rwₒ [← F.c.cut_injT (X := 1), F.c.cut_sup, F.c.cut_imT, F.c.cut_imT,
    F.c.cut_fullT, F.arr_incl, F.arr_incl, F.c.ob_one]

private lemma below_one (T : W.Twist g) {d} (hd : Bill.Over d g) (h : d ≤ 0) :
    W.Below (T.line d) 1 := by
  simpa only [T.line_zero] using T.monotone hd Bill.over_zero h

attribute [local wt] Reading.map_src Reading.map_tgt
private lemma push_lit (L : W.Lit g) :
    ∃ M : V.Lit g, F.PreservesLit L M := by
  exact ⟨{
    line := fun d => F.c.ob (L.line d)
    isLine := fun d => ⟨F.bundle (L.isLine d).bundle, by rw [F.eta_ob, (L.isLine d).eta, F.g.ob_one]⟩
    line_zero := by rw [L.line_zero, F.c.ob_one]
    line_add := fun d e => by rwₒ [L.line_add d e, F.c.ob_mul]
    monotone := fun d e h => F.below (L.monotone d e h)
    d_line := fun d => by rw [F.d, L.d_line d]
    cover := fun d e h => (cover_iff F
      (below_one _ d (le_sup_left.trans h.le)) (below_one _ e (le_sup_right.trans h.le))).mp
      (L.cover d e h)

    obj := fun X => F.c.ob (L.obj X)
    obj_one := by rw [L.obj_one, F.c.ob_one]
    obj_add := fun _ _ => by rw [L.obj_add, F.c.ob_plusT]
    obj_mul := fun _ _ => by rwₒ [L.obj_mul, F.c.ob_mul]
    neutral := fun x => F.neutral (L.neutral x)

    map := fun A => F.g.arr (L.map A)
    map_on := fun A => F.eta_on (L.map_on A)
    map_id := fun x => by rw [L.map_id x, F.eta_ob, F.g.arr_idT]
    map_add := fun a b => by rwₒ [L.map_add a b, F.g.arr_addT]
    map_comp := fun b a => by rwₒ [L.map_comp b a, F.g.arr_compT]
    map_ten := fun a b => by rwₒ [L.map_ten a b, F.g.arr_mul]
    map_fst := fun x y h => by rw [L.map_fst x y h, F.g.arr_fstT, F.eta_ob, F.eta_ob]
    map_snd := fun x y h => by rw [L.map_snd x y h, F.g.arr_sndT, F.eta_ob, F.eta_ob]
    map_swap := fun x y => by rwₒ [L.map_swap x y, F.g.arr_swap, F.eta_ob, F.eta_ob]
    map_lunit := fun x => by rw [L.map_lunit x, F.g.arr_idT, F.eta_ob]
    map_runit := fun x => by rw [L.map_runit x, F.g.arr_idT, F.eta_ob]
    map_assoc := fun x y z => by
      rwₒ [L.map_assoc x y z, F.g.arr_idT, F.g.ob_mul, F.g.ob_mul, F.eta_ob, F.eta_ob, F.eta_ob]
    ultra := L.ultra
    ultra_le := L.ultra_le
    rank := fun a => by rw [len_arr]; exact L.rank a
    integral := fun a d p => by rwₒ [← F.c.ob_mul]; exact F.integral (L.integral a d p)
  }, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Lift lines through trim -/

variable [W.Dense] [W.Trimmed] [F.Trim]

private lemma trim_line (T : V.Twist g) (d : Bill) :
    ∃ A, d.Over g → W.Line A ∧ F.c.ob A = T.line d := by
  by_cases hd : d.Over g; swap
  · exact ⟨1, fun h => (hd h).elim⟩
  have hs := hd.sup Bill.over_zero
  obtain ⟨B,hB,hFB⟩ := F.trim_liftAbove (A := 1) (B := T.line (d ⊔ 0)) (by
    rw [F.c.ob_one, ← T.line_zero]; exact T.monotone Bill.over_zero hs le_sup_right)
  obtain ⟨A,hA,hFA⟩ := F.trim_liftBelow (A := B) (B := T.line d) (by
    rw [hFB]; exact T.monotone hd hs le_sup_left)
  exact ⟨A, fun _ => ⟨hA.line.mpr (hB.line.mp W.line_one), hFA⟩⟩

private lemma trim_twist (T : V.Twist g) :
    ∃ S : W.Twist g, ∀ {d : Bill}, d.Over g → F.c.ob (S.line d) = T.line d := by
  choose A h using trim_line F T
  have l {d} (d' : Bill.Over d g) := (h _ d').1
  have f {d} (d' : Bill.Over d g) := (h _ d').2
  have z : A 0 = 1 :=
    F.trim_bundle_inj ((l Bill.over_zero).eta.trans W.line_one.eta.symm)
      (l Bill.over_zero).bundle (by rw [f Bill.over_zero, T.line_zero, F.c.ob_one])
  have mono {d e} (d' : Bill.Over d g) (e' : Bill.Over e g) (p : d ≤ e) :=
    (F.trim_below_iff ((l d').eta.trans (l e').eta.symm)).mp
      (by rw [f d', f e']; exact T.monotone d' e' p)
  have below {d} (d' : Bill.Over d g) (p : d ≤ 0) : W.Below (A d) 1 := by
    rw [← z]; exact mono d' Bill.over_zero p
  exact ⟨{
    line := A
    isLine := l
    line_zero := z
    line_add := fun d e =>
      F.trim_bundle_inj ((l (d.add e)).eta.trans ((l d).mul (l e)).eta.symm)
        (l (d.add e)).bundle
        (by rwₒ [F.c.ob_mul, f (d.add e), f d, f e, T.line_add d e])
    monotone := mono
    d_line := fun d => by rw [← F.d, f d, T.d_line d]
    cover := fun d e h => (cover_iff F
      (below d (le_sup_left.trans h.le)) (below e (le_sup_right.trans h.le))).mpr (by
        rw [f d, f e, T.cover d e h])
  }, f⟩

/-! ## Lift literal matrices through trim -/

private lemma lift_shapes (M : V.Lit g) :
    ∃ obj : Mold → W.C.Ob, obj 1 = 1 ∧
      (∀ X Y, obj (X+Y) = obj X ⊞ obj Y) ∧
      (∀ X Y, obj (X*Y) = obj X * obj Y) ∧
      ∀ X, F.c.ob (obj X) = M.obj X := by
  choose k hk using fun X => Strong.Trim.surj (F := F) (M.obj X)
  let o : Mold → W.C.Ob := Mold.rec 1 (k .block) (fun i n e => k (.atom i n e))
    (fun _ _ a b => a ⊞ b) (fun _ _ a b => a * b)
  refine ⟨o,rfl,fun _ _ => rfl, fun _ _ => rfl, fun X => ?_⟩
  induction X with
  | one =>
    change F.c.ob 1 = M.obj 1
    rw [M.obj_one, F.c.ob_one]
  | block => exact hk _
  | atom => exact hk _
  | add X Y a b =>
    change F.c.ob (o X ⊞ o Y) = M.obj (X+Y)
    rw [F.c.ob_plusT, M.obj_add, a, b]
  | mul X Y a b =>
    change F.c.ob (o X * o Y) = M.obj (X*Y)
    rwₒ [F.c.ob_mul, M.obj_mul, a, b]

open Mold.Mat

private lemma trim_lit (M : V.Lit g) :
    ∃ L : W.Lit g, F.PreservesLit L M := by
  obtain ⟨T,l⟩ := trim_twist F M.toTwist
  obtain ⟨o,u,a,m,fo⟩ := lift_shapes F M
  have eta (X) : F.g.ob (W.η.ob (o X)) = V.η.ob (M.obj X) :=
    (F.eta_ob _).symm.trans (by rw [fo])
  have lift {X Y : Mold} {A : X.Mat Y} (ha : A.Good g)
      {d : Bill} (hd : d.Over g) (p : Pays d (entries A)) :
      ∃ f, W.Integral (o X) (T.line d * o Y) f ∧ F.g.arr f = M.map A :=
    F.trim_liftIntegral (by
      rwₒ [F.c.ob_mul, l hd, fo, fo]
      exact M.integral ha hd p)
  have get {X Y : Mold} (A : X.Mat Y) :
      ∃ f, (f :ₒ W.η.ob (o X) ⟶ W.η.ob (o Y)) ∧ (A.Global g → F.g.arr f = M.map A) := by
    by_cases h : A.Global g; swap
    · exact ⟨Ob.zero (W.η.ob (o X)) (W.η.ob (o Y)), by wt, fun t => (h t).elim⟩
    obtain ⟨d,hd,-,p⟩ := h.bounded.exists_over g
    obtain ⟨f,hf,ef⟩ := lift h.toGood hd p
    have t := hf.on
    rw [(T.isLine hd).eta_ob] at t
    exact ⟨f,t,fun _ => ef⟩
  choose map t fmap using @get
  have eqn {X Y : Mold} {A : X.Mat Y} := fmap A
  exact ⟨{
    toTwist := T
    obj := o
    obj_one := u
    obj_add := a
    obj_mul := m
    neutral := fun x => F.neutral_of (by rw [fo]; exact M.neutral x)
    map := map
    map_on := t
    map_id := fun x => by
      rwₒ [← F.g.arr_injT, eqn (global_id x), F.g.arr_idT, eta, M.map_id x]
    map_add := fun h k => by
      rwₒ [← F.g.arr_injT, eqn (h.add k), F.g.arr_addT, eqn h, eqn k, M.map_add h k]
    map_comp := fun h k => by
      rwₒ [← F.g.arr_injT, eqn (h.comp k), F.g.arr_compT, eqn h, eqn k, M.map_comp h k]
    map_ten := fun h k => by
      rwₒ [← F.g.arr_injT, eqn (h.ten k), F.g.arr_mul, eqn h, eqn k, M.map_ten h k]
    map_fst := fun x y h => by
      rwₒ [← F.g.arr_injT, eqn (global_fst x y h), F.g.arr_fstT, eta, eta, M.map_fst x y h]
    map_snd := fun x y h => by
      rwₒ [← F.g.arr_injT, eqn (global_snd x y h), F.g.arr_sndT, eta, eta, M.map_snd x y h]
    map_swap := fun x y => by
      rwₒ [← F.g.arr_injT, eqn (global_swap x y), F.g.arr_swap, eta, eta, M.map_swap x y]
    map_lunit := fun x => by
      rwₒ [← F.g.arr_injT, eqn (global_lunit x), F.g.arr_idT, eta, M.map_lunit x]
    map_runit := fun x => by
      rwₒ [← F.g.arr_injT, eqn (global_runit x), F.g.arr_idT, eta, M.map_runit x]
    map_assoc := fun x y z => by
      rwₒ [← F.g.arr_injT, eqn (global_assoc x y z), F.g.arr_idT, F.g.ob_mul, F.g.ob_mul,
        eta, eta, eta, M.map_assoc x y z]
    ultra := M.ultra
    ultra_le := M.ultra_le
    rank := fun h => by rw [← len_arr F, eqn h]; exact M.rank h
    integral := fun {X Y A d} h hd p => by
      obtain ⟨f,hf,ef⟩ := lift h hd p
      have s := hf.on
      rw [(T.isLine hd).eta_ob] at s
      have : map A = f := by rwₒ [← F.g.arr_injT, eqn (h.global p), ef]
      rw [this]
      exact hf
  }, rfl, fun _ => fo _, eqn, l⟩

public theorem coordTheory : CoordTheory where
  install := Lit.install
  install_dense := install_dense
  map_here := map_here
  map_coords := Map.coords_of_lit
  push_here := push_here
  push_lit F _ L := push_lit F L
  trim_lit F _ _ M := trim_lit F M

end OAI.NumberTheory.BSD.RADCOM.Coh
