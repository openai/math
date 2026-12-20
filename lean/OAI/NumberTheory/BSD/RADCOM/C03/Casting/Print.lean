module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Pattern
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.RenderAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Embedding
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G Sheet

variable {U : Studio} {P : Carpet U} {We : Type} {ν : We → ℝ}

/-- A realization after an extension (also require positive weights). -/
structure Print (D : Drawing P ν) (W : Coh) where
  Q : Carpet U
  input : Q.Input D.N
  e : P.Emb Q
  better : e.Better
  R : Q.Realization W
  pos (v) : 0 < ν v

theorem Drawing.printExists [Carpet.Theory] [Carpet.RealizationTheory] (D : Drawing P ν)
    (h : ∀ v, 0 < ν v) :
    ∃ (W : Coh) (_ : W.Strict), W.Metric ∧ W.Dense ∧ W.Trimmed ∧ W.G.FreeShape ∧
      W.TensorCompat ∧ Nonempty (Print D W) := by
  obtain ⟨Q, i, r, u, e, b⟩ := Carpet.extend_ready D.input D.standard
  obtain ⟨W, s, m, d, t, f, a, R, -⟩ := Carpet.RealizationTheory.realize r
  exact ⟨W, s, m, d, t, f, a u, ⟨Q, i, e, b, R, h⟩⟩

namespace Print

variable {D : Drawing P ν} {W : Coh} (p : Print D W) {A B : U.Obj}

section
variable (l : p.R.Link A) (m : p.R.Link B)

lemma r : W.r (p.R.bun l) = P.rk A := by
  rw [Coh.r, p.R.eta, p.R.rk, p.e.rk]

lemma d : W.d (p.R.bun l) = P.total A := (p.R.d l).trans (p.better.total A)

lemma neutral (h : D.N A) : W.Neutral (p.R.bun l) := by
  rw [Coh.neutral_iff, p.R.d]
  have n := p.input.neutral h
  refine ⟨p.R.bundle l, n.total, fun x hx => ?_⟩
  have le := hx.le
  rw [p.R.eta] at le
  obtain ⟨y, rfl⟩ := p.R.cut_surj l le
  have hy := (p.R.reg l y).mp hx
  rw [p.R.deg l hy]
  exact n.nonpos hy

/-- Image of a symbolic cut in the realized symbol (after extension). -/
def showCut (x : P.Cut A) : W.G.Cut := p.R.cut l (p.e.cut x)

lemma host (x) : W.Host (p.R.bun l) (p.showCut l x) :=
  ⟨p.R.bundle l, by rw [p.R.eta]; exact p.R.cut_le ..⟩

lemma showCut_bot : p.showCut l ⊥ = ⊥ := by rw [showCut, p.e.bot, p.R.cut_bot]

lemma showCut_top : p.showCut l ⊤ = (p.R.ob l).full := by
  rw [showCut, p.e.top, p.R.cut_top]

lemma showCut_inf (x y) : p.showCut l (x ⊓ y) = p.showCut l x ⊓ p.showCut l y := by
  rw [showCut, p.e.inf, p.R.cut_inf]; rfl

lemma showCut_sup (x y) : p.showCut l (x ⊔ y) = p.showCut l x ⊔ p.showCut l y := by
  rw [showCut, p.e.sup, p.R.cut_sup]; rfl

lemma showCut_finset_sup {ι : Type*} (s : Finset ι) (x : ι → P.Cut A) :
    p.showCut l (s.sup x) = s.sup fun i => p.showCut l (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, showCut_bot]
  | insert i s h ih => rw [Finset.sup_insert, showCut_sup, ih, Finset.sup_insert]

lemma len_showCut (x) : len (p.showCut l x) = len x := by
  rw [showCut, p.R.len_cut, p.e.len_cut]

lemma showCut_map (f) (x) :
    p.showCut m (P.map f x) = (p.R.arr l m f).map (p.showCut l x) := by
  rw [showCut, p.e.map, p.R.cut_map l]
  rfl

lemma showCut_graph (f) :
    p.showCut (p.R.plus l m) (P.graph f) = (p.R.arr l m f).graph := by
  rw [showCut, p.e.graph, p.R.cut_graph]

lemma showCut_right (x) :
    p.showCut (p.R.mul l m) (P.right x B) = p.showCut l x * (p.R.ob m).full := by
  rw [showCut, p.e.right, p.R.cut_right]; rfl

lemma reg {x} (h : P.Reg x) : W.Reg (p.R.bun l) (p.showCut l x) :=
  (p.R.reg ..).mpr (p.better.reg h)

lemma le_deg {x} (h : P.Reg x) : P.deg x ≤ W.deg (p.R.bun l) (p.showCut l x) := by
  rw [showCut, p.R.deg l (p.better.reg h)]
  exact p.better.deg h

lemma diff {f} {k} (h : P.Glide f k) {x} (hx : P.Reg x) :
    W.deg (p.R.bun m) ((p.R.arr l m f).map (p.showCut l x)) -
      W.deg (p.R.bun l) (p.showCut l x) =
      P.deg (P.map f x) - P.deg x := by
  rw [← showCut_map, showCut, showCut, p.R.deg l (p.better.reg hx),
    p.R.deg m (p.better.reg ((h.move.reg _).mpr hx))]
  exact p.better.diff h hx

lemma integral {f} (h : P.Integral f) :
    W.Integral (p.R.bun l) (p.R.bun m) (p.R.arr l m f) :=
  (p.R.integral l m f).mpr (p.better.integral h)

/-- Realize wires as bundle maps; used between neutral symbols. -/
def lift (f : U.Hom A B) : W.C.Arr := W.lift (p.R.bun l) (p.R.bun m) (p.R.arr l m f)

lemma lift_on (f) : p.lift l m f :ₒ p.R.bun l ⟶ p.R.bun m := W.lift_on ..

lemma lift_id : p.lift l l (U.id A) = (p.R.bun l).id := by
  rw [lift, p.R.arr_id, ← p.R.eta, W.lift_id (p.R.bundle l)]

lemma lift_zero : p.lift l m 0 = (p.R.bun l).zero (p.R.bun m) := by
  rw [lift, p.R.arr_zero, ← p.R.eta, ← p.R.eta,
    W.lift_zero (p.R.bundle l) (p.R.bundle m)]

variable (a : D.N A) (b : D.N B)
include a b

lemma integral_wire (f) : W.Integral (p.R.bun l) (p.R.bun m) (p.R.arr l m f) :=
  p.integral l m (D.wires a b f)

lemma eta_lift (f) : W.η.arr (p.lift l m f) = p.R.arr l m f :=
  (p.integral_wire l m a b f).eta_lift

lemma lift_add (f g) : p.lift l m (f + g) = p.lift l m f + p.lift l m g := by
  rw [lift, p.R.arr_add]
  exact (p.integral_wire l m a b f).lift_add (p.integral_wire l m a b g)

lemma iso_lift {f} (hf : U.IsIso f) : (p.lift l m f).Iso := by
  have h : W.d (p.R.bun m) ≤ W.d (p.R.bun l) := by
    rw [(p.neutral m b).eq, (p.neutral l a).eq]
  exact ((p.integral_wire l m a b f).isom (p.R.arr_iso l m hf) h).iso_lift

end

lemma lift_comp {C} (l : p.R.Link A) (m : p.R.Link B) (n : p.R.Link C)
    (a : D.N A) (b : D.N B) (c : D.N C) (g f) :
    p.lift l n (U.comp g f) = p.lift m n g ⊚ p.lift l m f := by
  rw [lift, p.R.arr_comp m]
  exact (p.integral_wire m n b c g).lift_comp (p.integral_wire l m a b f)

include p in
lemma scaled : W.Scaled where
  exists_scale t h := by
    obtain ⟨A, B, ha, hb, rk, e⟩ := D.scale t h
    let l := p.R.pick A
    let m := p.R.pick B
    refine ⟨_, _, p.lift (p.R.mul l m) p.R.one (U.transport e), p.neutral l ha, p.neutral m hb,
      (p.r l).trans rk, ?_,
      p.iso_lift _ _ (D.input.mul ha hb) D.input.one (U.transport_iso e)⟩
    have := p.lift_on (p.R.mul l m) p.R.one (U.transport e)
    rwa [p.R.bun_mul, p.R.bun_one] at this

/-! ## Twins

Think of T.f as the change **to** the actual form from the base symbol.
Realize along the new link in which the change is by literal generic
identity. Thus we inherit literal inclusions, twist compatibility, exact
difference of degrees.
-/

def newLink (l : p.R.Link A) (T : Twin A) : p.R.Link T.B :=
  (p.R.lift_id l T.iso).choose

def form (l : p.R.Link A) (T : Twin A) := p.R.bun (p.newLink l T)

section
variable (l : p.R.Link A) (T : Twin A)

lemma arr_newLink : p.R.arr l (p.newLink l T) T.f = (p.R.ob l).id :=
  (p.R.lift_id l T.iso).choose_spec

lemma ob_newLink : p.R.ob (p.newLink l T) = p.R.ob l :=
  (p.R.tgt ..).symm.trans (congrArg Arr.tgt (p.arr_newLink l T))

lemma eta_form : W.η.ob (p.form l T) = p.R.ob l := by
  rw [form, p.R.eta, ob_newLink]

lemma d_form : W.d (p.form l T) = P.total T.B := p.d (p.newLink l T)

lemma form_same : p.form l (.same A) = p.R.bun l := by
  exact congrArg p.R.bun (p.R.link_ext l (Twin.same A).iso
    ((p.arr_newLink l (.same A)).trans (p.R.arr_id l).symm))

variable {T}

lemma below_form {T'} (h : Twin.Below P T T') : W.Below (p.form l T) (p.form l T') := by
  obtain ⟨g, hg, e⟩ := h
  have id := (p.arr_newLink l T').symm
  rw [← e, p.R.arr_comp (p.newLink l T), arr_newLink,
    Arr.comp_id ((p.R.src _ _ g).trans (p.ob_newLink l T))] at id
  constructor
  rw [eta_form, id]
  exact p.integral _ _ hg

lemma form_twist (L : Twin (1 : U.Obj)) (T : Twin A) :
    p.form l (L.twist T) = p.form p.R.one L * p.form l T := by
  unfold form
  rw [← p.R.bun_mul]
  refine congrArg p.R.bun (p.R.link_ext l (L.twist T).iso ?_)
  rw [arr_newLink]
  let m := p.R.mul (p.newLink p.R.one L) (p.newLink l T)
  let f := U.comp (U.tensor L.f T.f) (U.transport (one_mul A).symm)
  have comp : U.comp f (U.transport (one_mul A)) = U.tensor L.f T.f := by
    dsimp only [f]
    rw [U.comp_assoc, U.comp_transport_transport, U.transport_refl, U.comp_id]
  have h := p.R.arr_comp l (p.R.mul p.R.one l) m f
    (U.transport (one_mul A))
  rw [p.R.coherence_one_mul, Arr.comp_id (p.R.src ..), comp] at h
  change (p.R.ob l).id = p.R.arr l m f
  rw [← h]
  dsimp only [m]
  rw [p.R.arr_tensor, arr_newLink, arr_newLink, ← Tensor.id_mul, p.R.ob_one, one_mul]

lemma diff_form {k} (h : P.Glide T.f k) {x} (hx : P.Reg x) :
    W.deg (p.form l T) (p.showCut l x) - W.deg (p.R.bun l) (p.showCut l x) =
      P.deg (P.map T.f x) - P.deg x := by
  have le : p.showCut l x ≤ (p.R.ob l).full := p.R.cut_le ..
  have d := p.diff l (p.newLink l T) h hx
  rw [arr_newLink, Ob.map_id, inf_eq_left.mpr le] at d
  exact d

lemma diff_form_plus (m : p.R.Link B) {L : Twin B} {k}
    (h : P.Glide (U.plusMap T.f L.f) k) {x} (hx : P.Reg x) :
    W.deg (p.form l T ⊞ p.form m L) (p.showCut (p.R.plus l m) x) -
        W.deg (p.R.bun l ⊞ p.R.bun m) (p.showCut (p.R.plus l m) x) = Twin.diff P T L x := by
  have le : p.showCut (p.R.plus l m) x ≤ (p.R.ob (p.R.plus l m)).full := p.R.cut_le ..
  have d := p.diff (p.R.plus l m) (p.R.plus (p.newLink l T) (p.newLink m L)) h hx
  rw [p.R.arr_plusMap, arr_newLink, arr_newLink, Arr.id_plus_id, ← p.R.ob_plus,
    Ob.map_id, inf_eq_left.mpr le, p.R.bun_plus, p.R.bun_plus] at d
  exact d

end
end Print
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
