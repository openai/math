module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Skin
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Markings of wires are metadata

Flattening through a tensor functor. Through `Skin.peel`, permissible arrows
are *exactly* the permissible arrows after forgetting markings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open scoped Ac NNReal

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D)

def connector (A : Ports C) {z : A.pos → D} (hz : ∀ i, z i = F (A.wire i)) :
    IsoA (A.shape.eval z) (F A.obj) :=
  Shape.rec (motive := fun s => (X : s.pos → C) → (z : s.pos → D) →
      (∀ i, z i = F (X i)) → IsoA (s.eval z) (F (s.eval X)))
    (fun _ _ _ => F.unit)
    (fun _ _ e => .ofEq (e ()))
    (fun _ _ l r X z e =>
      ((l (X <| .inl ·) (z <| .inl ·) (e <| .inl ·)).tensor
        (r (X <| .inr ·) (z <| .inr ·) (e <| .inr ·))).trans (F.mul _ _))
    A.shape A.wire z hz

/-- Like `Ports.send`, coordinates written out without `vectors`. -/
abbrev ferry (A : Ports C) : Ports D :=
  ⟨A.shape, fun i => F (A.wire i), A.time, A.color⟩

/-- Canonical comparison via tensor functor structure isos. -/
abbrev latch (A : Ports C) : IsoA (ferry F A).obj (F A.obj) :=
  connector F A (fun _ => rfl)

/-- Apply a functor to flat arrows, identifying products via canonical isos. -/
def lay (A B : Ports C) (f : Mor A.obj B.obj) : Mor (ferry F A).obj (ferry F B).obj :=
  (latch F A).hom ≫ₐ F.map f ≫ₐ (latch F B).inv

private theorem connect_send (A : Ports C) :
    connector F A (A.send_wire F (r := 1)) = Rotor.joint F A := by
  induction A using Ports.induction with
  | one => rfl
  | leaf => rfl
  | pair A B ha hb =>
    rw [Rotor.joint_pair, ←ha, ←hb]
    rfl

private theorem plain (r : ℝ≥0) (A : Ports C)
    (motive : (Z : Ports D) → IsoA Z.obj (F A.obj) → Prop)
    (h : motive (A.send F r) (Rotor.joint F A)) :
    motive ((ferry F A).recolor fun i => r * A.color i) (latch F A) := by
  rw [←connect_send] at h
  suffices ∀ z d (hz : ∀ i, z i = F (A.wire i)) (_ : ∀ i, d i = r * A.color i),
      motive ⟨A.shape,z,A.time,d⟩ (connector F A hz) →
      motive ((ferry F A).recolor fun i => r * A.color i) (latch F A) from
    this _ _ (A.send_wire F (r := r)) (A.send_color F) h
  intro z d hz hd
  obtain rfl := funext hz
  obtain rfl := funext hd
  exact id

abbrev vessel (r : ℝ≥0) (A : Ports C) : Ports D :=
  (ferry F A).recolor (fun i => r * A.color i)

private theorem plain₂ (r : ℝ≥0) (A B : Ports C)
    (motive : (X Y : Ports D) → (Mor A.obj B.obj → Mor X.obj Y.obj) → Prop)
    (h : motive (A.send F r) (B.send F r) (Rotor.send F A B)) :
    motive (vessel F r A) (vessel F r B) (lay F A B) :=
  plain F r A (fun X e => motive X (vessel F r B)
    (fun f => e.hom ≫ₐ F.map f ≫ₐ (latch F B).inv))
    (plain F r B (fun Y e => motive (A.send F r) Y
      (fun f => (Rotor.joint F A).hom ≫ₐ F.map f ≫ₐ e.inv)) h)

variable {A B : Ports C}

theorem lay_runs {f} (h : Runs A B f) :
    Runs (ferry F A) (ferry F B) (lay F A B f) :=
  (plain₂ F 1 A B (fun X Y q => Runs X Y (q f)) (h.send F 1)).recolor A.color B.color

theorem pull_plain {H : Type} (p : Price D H) (r : ℝ≥0)
    {L : Type} [Finite L] (G : Tensor.Format (H × ℝ) L) (s f) :
    (p.pull F r).val A B G s f =
      p.val (vessel F r A) (vessel F r B) G s (fun i => lay F A B (f i)) :=
  plain₂ F r A B (fun X Y q =>
    (p.pull F r).val A B G s f = p.val X Y G s (fun i => q (f i))) rfl

namespace Skin
variable (S : Skin D)

abbrev skinless (A : Ports S.cat) : Ports D := ferry S.peel A

/-- Canonical identification of flat-arrow spaces after forgetting markings. -/
def unmask (A B : Ports S.cat) :
    Mor A.obj B.obj ≃ Mor (S.skinless A).obj (S.skinless B).obj where
  toFun := lay S.peel A B
  invFun f := show Mor (S.peel A.obj) (S.peel B.obj) from
    (latch S.peel A).inv ≫ₐ f ≫ₐ (latch S.peel B).hom
  left_inv f := by
    change (latch S.peel A).inv ≫ₐ lay S.peel A B f ≫ₐ _ = S.peel.map f
    simp [lay]
  right_inv f := by
    change (latch S.peel A).hom ≫ₐ ((latch S.peel A).inv ≫ₐ f ≫ₐ _) ≫ₐ _ = f
    simp

set_option backward.isDefEq.respectTransparency.types false in
theorem unmask_seq (A B E : Ports S.cat) (f g) :
    S.unmask A E (f ≫ₐ g) = S.unmask A B f ≫ₐ S.unmask B E g := by
  simp [unmask,lay]

theorem unmask_leaf (x t c y u d) (f) :
    S.unmask (.leaf x t c) (.leaf y u d) f = S.strip f := by
  change aid _ ≫ₐ S.strip f ≫ₐ aid _ = _
  simp

theorem unmask_one (f) :
    S.unmask .one .one f = S.strip f := by
  change aid _ ≫ₐ S.strip f ≫ₐ aid _ = _
  simp

end Skin

/-! ### Structural naturality for rereading marked arrows -/

abbrev latch_left {X : Type} {a b : Shape} (f : (a.pair b).pos → X) :=
  fun i => f (.inl i)
abbrev latch_right {X : Type} {a b : Shape} (f : (a.pair b).pos → X) :=
  fun i => f (.inr i)
abbrev lid (s : Shape) (x : s.pos → C) : IsoA (s.eval (fun i => F (x i))) (F (s.eval x)) :=
  latch F ⟨s,x,0,0⟩

theorem lid_pair (a b : Shape) (x) :
    lid F (a.pair b) x =
      ((lid F a (latch_left x)).tensor (lid F b (latch_right x))).trans (F.mul _ _) := rfl

private theorem lid_nat (s : Shape) {x y} (f : ∀ i : s.pos, Mor (x i) (y i)) :
    (lid F s x).hom ≫ₐ F.map (s.map f) =
      s.map (fun i => F.map (f i)) ≫ₐ (lid F s y).hom := by
  induction s with
  | one =>
    change F.unit.hom ≫ₐ F.map (aid _) = aid _ ≫ₐ F.unit.hom
    simp
  | leaf =>
    change aid _ ≫ₐ F.map (f ()) = F.map (f ()) ≫ₐ aid _
    simp
  | pair a b l r =>
    simp only [lid_pair, IsoA.trans_hom, Shape.map_pair, Mor.seq_assoc, IsoA.tensor]
    rw [← F.mul_nat, ← Mor.seq_assoc, tMap_seq_tMap,
      l, r, ← tMap_seq_tMap, Mor.seq_assoc]

theorem lay_map (s : Shape) {x y t u c d} (f : ∀ i : s.pos, Mor (x i) (y i)) :
    lay F ⟨s,x,t,c⟩ ⟨s,y,u,d⟩ (s.map f) = s.map (fun i => F.map (f i)) := by
  change (lid F s x).hom ≫ₐ _ ≫ₐ (lid F s y).inv = _
  rw [←Mor.seq_assoc,lid_nat]
  simp

namespace Skin
variable (S : Skin D)

theorem unmask_map (s : Shape) {x y t u c d} (f : ∀ i : s.pos, Mor (x i) (y i)) :
    S.unmask ⟨s,x,t,c⟩ ⟨s,y,u,d⟩ (s.map f) = s.map (fun i => S.strip (f i)) :=
  lay_map _ _ _

theorem lid_peel (a b : Shape) (x) :
    lid S.peel (a.pair b) x =
      ((lid S.peel a (latch_left x)).tensor (lid S.peel b (latch_right x))) := by
  rw [lid_pair]; exact IsoA.ext (Mor.seq_aid _)

variable (m : ∀ x, S.mark (F x))

private theorem reconnect (s : Shape) (x) :
    (lid S.peel s (fun i => S.attach F m (x i))).hom ≫ₐ
      S.strip (lid (S.attach F m) s x).hom =
    (lid F s x).hom := by
  induction s with
  | one => exact Mor.aid_seq _
  | leaf => exact Mor.aid_seq _
  | pair a b l r =>
    rw [lid_peel,lid_pair,lid_pair]
    simp only [IsoA.trans_hom,IsoA.tensor]
    erw [←l, ←r, ← tMap_seq_tMap, Mor.seq_assoc]
    rfl

theorem unmask_attach (A B : Ports C) (f) :
    S.unmask (ferry (S.attach F m) A) (ferry (S.attach F m) B)
      (lay (S.attach F m) A B f) = lay F A B f := by
  let G := S.attach F m
  have e (P : Ports C) : (latch F P).hom =
      (latch S.peel (ferry G P)).hom ≫ₐ S.peel.map (latch G P).hom :=
    (reconnect F S m _ P.wire).symm
  have q : S.peel.map (lay G A B f) ≫ₐ S.peel.map (latch G B).hom =
      S.peel.map (latch G A).hom ≫ₐ S.peel.map (G.map f) := by
    rw [←AF.map_seq, ←AF.map_seq]
    simp [lay]
  apply (latch F B).hom_isIso.cancel_right.mp
  change (lay S.peel (ferry G A) (ferry G B) (lay G A B f)) ≫ₐ _ = _
  rw [lay]
  change _ = ((latch F A).hom ≫ₐ _ ≫ₐ (latch F B).inv) ≫ₐ _
  erw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc (latch F A).hom, Mor.seq_assoc (F.map f),
    IsoA.inv_hom, Mor.seq_aid, e B,e A,IsoA.inv_hom_seq,q, Mor.seq_assoc]
  rfl

private theorem lid_id (s : Shape) (x : s.pos → C) :
    lid (TFun.id C) s x = .refl _ := by
  induction s with
  | one => rfl
  | leaf => rfl
  | pair a b l r =>
    rw [lid_pair,l,r]
    apply IsoA.ext
    change aid _ ⊗ₐ aid _ ≫ₐ aid _ = aid _
    simp

private theorem lay_id (A B : Ports C) (f) : lay (TFun.id C) A B f = f := by
  change (lid (TFun.id C) _ A.wire).hom ≫ₐ _ ≫ₐ (lid (TFun.id C) _ B.wire).inv = f
  rw [lid_id,lid_id]
  change aid _ ≫ₐ f ≫ₐ aid _ = _
  simp

theorem runs_iff (A B : Ports S.cat) (f) :
    Runs A B f ↔ Runs (S.skinless A) (S.skinless B) (S.unmask A B f) := by
  refine ⟨lay_runs _, fun h => ?_⟩
  let G := S.attach (TFun.id D) S.blank
  let z := S.unmask A B f
  let A' := ferry G (S.skinless A)
  let B' := ferry G (S.skinless B)
  let g : Mor A'.obj B'.obj := lay G (S.skinless A) (S.skinless B) z
  have hg : Runs A' B' g := lay_runs _ h
  have gq : S.unmask A' B' g = z :=
    (S.unmask_attach (TFun.id D) S.blank (S.skinless A) (S.skinless B) z).trans (lay_id _ _ _)
  let a : ∀ i, Mor (A.wire i) (A'.wire i) := fun i => aid (A.wire i).1
  let b : ∀ i, Mor (B'.wire i) (B.wire i) := fun i => aid (B.wire i).1
  have ar : Runs A A' (A.shape.map a) := Runs.shape a _ _ (le_refl A.time)
  have br : Runs B' B (B.shape.map b) := Runs.shape b _ _ (le_refl B.time)
  have aq : S.unmask A A' (A.shape.map a) = aid (S.skinless A).obj :=
    (S.unmask_map _ _).trans (A.shape.map_aid (S.skinless A).wire)
  have bq : S.unmask B' B (B.shape.map b) = aid (S.skinless B).obj :=
    (S.unmask_map _ _).trans (B.shape.map_aid (S.skinless B).wire)
  suffices f = A.shape.map a ≫ₐ g ≫ₐ B.shape.map b by
    rw [this]
    exact ar.seq (hg.seq br)
  apply (S.unmask A B).injective
  erw [unmask_seq S A A' B, unmask_seq S A' B' B, gq, aq, bq, Mor.seq_aid, Mor.aid_seq]

abbrev wireHome (n : ℕ) (x : S.trail.cat) :
    IsoA (S.sample n x) (S.trail.peel x) := (S.model x n).iso

abbrev homes (n : ℕ) (A : Ports S.trail.cat) :
    IsoA (ferry (S.sample n) A).obj (S.trail.skinless A).obj :=
  A.shape.iso (fun i => S.wireHome n (A.wire i))

variable (n : ℕ)

private theorem sample_pair (a b : Shape) (x) :
    lid (S.sample n) (a.pair b) x =
      ((lid (S.sample n) a (latch_left x)).tensor (lid (S.sample n) b (latch_right x))) := by
  rw [lid_pair]; exact IsoA.ext (Mor.seq_aid _)

private theorem wired (s : Shape) (x : s.pos → S.trail.cat) :
    (lid (S.sample n) s x).hom ≫ₐ (S.wireHome n _).hom =
      s.map (fun i => (S.wireHome n (x i)).hom) ≫ₐ (lid S.trail.peel s x).hom := by
  induction s with
  | one => rfl
  | leaf =>
    change aid _ ≫ₐ (S.wireHome n (x ())).hom = (S.wireHome n (x ())).hom ≫ₐ aid _
    simp
  | pair a b l r =>
    rw [sample_pair,lid_peel,Shape.map_pair]
    simp only [IsoA.tensor]
    erw [tMap_seq_tMap (a.map _) (b.map _), ←l, ←r, ← tMap_seq_tMap]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem lay_sample (A B : Ports S.trail.cat) (f) :
    lay (S.sample n) A B f =
      (S.homes n A).hom ≫ₐ S.trail.unmask A B f ≫ₐ (S.homes n B).inv := by
  have e (P : Ports S.trail.cat) :
      ((latch (S.sample n) P).trans (S.wireHome n _)) =
        (S.homes n P).trans (latch S.trail.peel P) :=
    IsoA.ext (wired _ _ _ _)
  calc
    _ = ((latch (S.sample n) A).trans (S.wireHome n _)).hom ≫ₐ S.trail.peel.map f ≫ₐ
        ((latch (S.sample n) B).trans (S.wireHome n _)).inv := by
          simp only [lay,IsoA.trans_hom,IsoA.trans_inv,Mor.seq_assoc]
          have h : (S.sample n).map f =
              (S.wireHome n _).hom ≫ₐ S.trail.peel.map f ≫ₐ (S.wireHome n _).inv := rfl
          rw [h,Mor.seq_assoc,Mor.seq_assoc]
    _ = _ := by
      rw [e,e]
      simp [unmask,lay]

end Skin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
