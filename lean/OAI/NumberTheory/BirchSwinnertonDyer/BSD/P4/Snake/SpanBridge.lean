module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bridge

/-!
# Bridges of spans

Two spans match if primitive data coincide under respective pulls,
intertwining all the transports. Thus both legs are external products
when matching a smaller grid plus spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C D V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* V] [Abelian V]
  {S : Scene ι T} {P : Pull T C V} {Q : Pull T D V}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable [LinearOrder ι] {I J : Finset ι}

namespace PGrid

/-- A bridge of grids. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (X : PGrid S C I J) (Y : PGrid S D I J) where
  leftIn : P.Rigid S I
  rightIn : Q.Rigid S I
  left : P.Rigid S J
  right : Q.Rigid S J
  row {i : ι} (hi : i ∈ J) : PosSys.Bridge P Q (X.row hi) (Y.row hi)
  edge {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I) :
    P.u.map (((X.t hi hj lt).v hx).ar _ .refl) ≫
        (((row hi).v hx).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom =
      (((row hj).v hx).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom ≫
        Q.u.map (((Y.t hi hj lt).v hx).ar _ .refl)

namespace Bridge

attribute [reassoc] edge

variable {X : PGrid S C I J} {Y : PGrid S D I J} (b : Bridge P Q X Y)

abbrev base : NegSys.Bridge P Q X.base Y.base where
  left := b.left
  right := b.right
  v hi := (b.row hi).tuple
  edge hi hj lt := (b.row hj).slot_map (b.row hi)
    (b.left.slot hi hj lt) (b.right.slot hi hj lt) (.one X.disj hi _)
    (X.t hi hj lt) (Y.t hi hj lt) (fun _ hx => b.edge hi hj lt hx)

end Bridge
end PGrid

namespace NGrid

/-- A bridge of grids. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (X : NGrid S C I J) (Y : NGrid S D I J) where
  leftIn : P.Rigid S I
  rightIn : Q.Rigid S I
  left : P.Rigid S J
  right : Q.Rigid S J
  row {i : ι} (hi : i ∈ J) : NegSys.Bridge P Q (X.row hi) (Y.row hi)
  edge {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I) :
    P.u.map (((X.t hi hj lt).v hx).ar _ .refl) ≫
        (((row hj).v hx).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom =
      (((row hi).v hx).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom ≫
        Q.u.map (((Y.t hi hj lt).v hx).ar _ .refl)

namespace Bridge

attribute [reassoc] edge

variable {X : NGrid S C I J} {Y : NGrid S D I J} (b : Bridge P Q X Y)

abbrev base : PosSys.Bridge P Q X.base Y.base where
  left := b.left
  right := b.right
  v hi := (b.row hi).tuple
  edge hi hj lt := (b.row hi).slot_map (b.row hj)
    (b.left.slot hi hj lt) (b.right.slot hi hj lt) (.one X.disj hi _)
    (X.t hi hj lt) (Y.t hi hj lt) (fun _ hx => b.edge hi hj lt hx)

end Bridge
end NGrid

abbrev PGrid.Bridge.swap
    {X : PGrid S C I J} {Y : PGrid S D I J} (b : Bridge P Q X Y) :
    NGrid.Bridge P Q X.swap Y.swap where
  leftIn := b.left
  rightIn := b.right
  left := b.leftIn
  right := b.rightIn
  row hx :=
    { left := b.left
      right := b.right
      v := fun hi => (b.row hi).v hx
      edge := fun hi hj lt => b.edge hi hj lt hx }
  edge hx hy lt hi := (b.row hi).edge hx hy lt

abbrev NGrid.Bridge.swap
    {X : NGrid S C I J} {Y : NGrid S D I J} (b : Bridge P Q X Y) :
    PGrid.Bridge P Q X.swap Y.swap where
  leftIn := b.left
  rightIn := b.right
  left := b.leftIn
  right := b.rightIn
  row hx :=
    { left := b.left
      right := b.right
      v := fun hi => (b.row hi).v hx
      edge := fun hi hj lt => b.edge hi hj lt hx }
  edge hx hy lt hi := (b.row hi).edge hx hy lt

@[reassoc]
lemma PGrid.Bridge.exchange
    {X : PGrid S C I J} {Y : PGrid S D I J} (b : Bridge P Q X Y) :
    P.u.map X.exchange.hom ≫ b.swap.base.tuple.hom =
      b.base.tuple.hom ≫ Q.u.map Y.exchange.hom := by
  apply Y.swap.base.pull_ext b.rightIn
  intro x hx
  have h := b.base.map (b.swap.row hx) (X.column hx) (Y.column hx)
    (fun _ hi => (b.row hi).leg hx)
  rw [Category.assoc, b.swap.base.leg_rev, ← P.u.map_comp_assoc,
    X.exchange_leg_hom, Category.assoc, ← Q.u.map_comp, Y.exchange_leg_hom]
  exact h

namespace Eval

variable {X : PGrid S C I J} {Y : PGrid S D I J}
  {W : NegSys S C J} {U : NegSys S D J}

/-- A bridge of spans. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (A : Eval X W) (B : Eval Y U) where
  grid : PGrid.Bridge P Q X Y
  roof : NegSys.Bridge P Q W U
  left {i : ι} (hi : i ∈ J) : P.Pins S I i
  right {i : ι} (hi : i ∈ J) : Q.Pins S I i
  cap {i x : ι} (hi : i ∈ J) (hx : x ∈ I) :
    P.u.map (((A.cap hi).t hx).ar _ .refl) ≫
        ((roof.v hi).slot ((left hi).slot hx) ((right hi).slot hx)).hom =
      (((grid.row hi).v hx).slot ((left hi).slot hx) ((right hi).slot hx)).hom ≫
        Q.u.map (((B.cap hi).t hx).ar _ .refl)

namespace Bridge

attribute [reassoc] cap

variable {A : Eval X W} {B : Eval Y U} (b : Bridge P Q A B)

section

variable (hi : i ∈ J)

lemma exists_v :
    ∃ e : Coinc P Q (A.atRow hi).bundle (B.atRow hi).bundle,
      P.u.map (A.atRow hi).short.hom ≫ (b.grid.row hi).tuple.hom =
        e.hom ≫ Q.u.map (B.atRow hi).short.hom ∧
      P.u.map (A.atRow hi).top.hom ≫ (b.roof.v hi).hom =
        e.hom ≫ Q.u.map (B.atRow hi).top.hom := by
  apply (A.atRow hi).pull_exists (B.atRow hi) (b.left hi) (b.right hi)
    (b.grid.row hi).tuple (b.roof.v hi)
  intro x hx
  rw [PosSys.Cap.arm, PosSys.Cap.arm, On.pre_ar, On.pre_ar,
    P.u.map_comp, Q.u.map_comp, Category.assoc, b.cap, (b.grid.row hi).leg_slot_assoc]

def v : Coinc P Q (A.atRow hi).bundle (B.atRow hi).bundle :=
  (b.exists_v hi).choose

@[reassoc]
lemma short :
    P.u.map (A.atRow hi).short.hom ≫ (b.grid.row hi).tuple.hom =
        (b.v hi).hom ≫ Q.u.map (B.atRow hi).short.hom :=
  (b.exists_v hi).choose_spec.left

@[reassoc]
lemma top :
    P.u.map (A.atRow hi).top.hom ≫ (b.roof.v hi).hom =
        (b.v hi).hom ≫ Q.u.map (B.atRow hi).top.hom :=
  (b.exists_v hi).choose_spec.right

@[reassoc]
lemma short_slot (p : P.Slot S F) (q : Q.Slot S F) :
    P.u.map ((A.atRow hi).short.ar F .nil) ≫ ((b.grid.base.v hi).slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map ((B.atRow hi).short.ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.short hi)

@[reassoc]
lemma top_slot (p : P.Slot S F) (q : Q.Slot S F) :
    P.u.map ((A.atRow hi).top.ar F .nil) ≫ ((b.roof.v hi).slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map ((B.atRow hi).top.ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.top hi)

end

abbrev pair : NegSys.Bridge P Q A.pair B.pair where
  left := b.roof.left
  right := b.roof.right
  v hi := b.v hi
  edge {i j} hi hj lt := by
    have out := Outside.one X.disj hi j
    apply (B.atRow hi).pull_slot_ext (b.right hi) out
    · rw [Category.assoc, Category.assoc, ← b.short_slot, ← P.u.map_comp_assoc,
        A.transport_short, ← Q.u.map_comp, B.transport_short,
        P.u.map_comp, Category.assoc, b.grid.base.edge, b.short_slot_assoc, Q.u.map_comp]
    · rw [Category.assoc, Category.assoc, ← b.top_slot, ← P.u.map_comp_assoc,
        A.transport_top, ← Q.u.map_comp, B.transport_top,
        P.u.map_comp, Category.assoc, b.roof.edge, b.top_slot_assoc, Q.u.map_comp]

@[reassoc]
lemma back :
    P.u.map A.back.hom ≫ b.grid.base.tuple.hom =
      b.pair.tuple.hom ≫ Q.u.map B.back.hom :=
  b.pair.map b.grid.base A.short B.short fun _ hi => b.short hi

@[reassoc]
lemma fwd {V₁ : Bundle S C} {V₂ : Bundle S D} {g : S.Tri J}
    {A : Eval X (NegSys.const V₁ g)} {B : Eval Y (NegSys.const V₂ g)}
    (b : Bridge P Q A B) (e : Coinc P Q V₁ V₂)
    (eq : ∀ ⦃i⦄ (hi : i ∈ J), (b.roof.v hi).hom = e.hom) :
    P.u.map A.fwd.hom ≫ e.hom =
      b.pair.tuple.hom ≫ Q.u.map B.fwd.hom := by
  apply A.pair.pull_ext b.pair.left (.pull b.pair.right V₂)
  intro i hi
  rw [← P.u.map_comp_assoc, A.fwd_leg_hom, b.pair.leg_assoc, ← Q.u.map_comp,
    B.fwd_leg_hom, ← eq hi]
  exact b.top hi

end Bridge
end Eval

abbrev NegSys.Bridge.const {V₁ : Bundle S C} {V₂ : Bundle S D}
    (p : P.Rigid S K) (q : Q.Rigid S K) (g : S.Tri K) (e : Coinc P Q V₁ V₂) :
    Bridge P Q (NegSys.const V₁ g) (NegSys.const V₂ g) where
  left := p
  right := q
  v _ := e
  edge _ _ _ := by simp [NegSys.const]

namespace Coeval

variable {X : NGrid S C I J} {Y : NGrid S D I J}
  {W : PosSys S C J} {U : PosSys S D J}

/-- A bridge of spans. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (A : Coeval X W) (B : Coeval Y U) where
  grid : NGrid.Bridge P Q X Y
  roof : PosSys.Bridge P Q W U
  left {i : ι} (hi : i ∈ J) : P.Pins S I i
  right {i : ι} (hi : i ∈ J) : Q.Pins S I i
  cap {i x : ι} (hi : i ∈ J) (hx : x ∈ I) :
    P.u.map (((A.cap hi).t hx).ar _ .refl) ≫
        (((grid.row hi).v hx).slot ((left hi).slot hx) ((right hi).slot hx)).hom =
      ((roof.v hi).slot ((left hi).slot hx) ((right hi).slot hx)).hom ≫
        Q.u.map (((B.cap hi).t hx).ar _ .refl)

namespace Bridge

attribute [reassoc] cap

variable {A : Coeval X W} {B : Coeval Y U} (b : Bridge P Q A B)

section

variable (hi : i ∈ J)

lemma exists_v :
    ∃ e : Coinc P Q (A.atRow hi).bundle (B.atRow hi).bundle,
      P.u.map (A.atRow hi).short.hom ≫ e.hom =
        (b.grid.row hi).tuple.hom ≫ Q.u.map (B.atRow hi).short.hom ∧
      P.u.map (A.atRow hi).top.hom ≫ e.hom =
        (b.roof.v hi).hom ≫ Q.u.map (B.atRow hi).top.hom := by
  apply (A.atRow hi).pull_exists (B.atRow hi) (b.left hi) (b.right hi)
    (b.grid.row hi).tuple (b.roof.v hi)
  intro x hx
  rw [NegSys.Cap.arm, NegSys.Cap.arm, On.post_ar, On.post_ar,
    P.u.map_comp, Q.u.map_comp, Category.assoc, (b.grid.row hi).leg_slot, b.cap_assoc]

def v : Coinc P Q (A.atRow hi).bundle (B.atRow hi).bundle :=
  (b.exists_v hi).choose

@[reassoc]
lemma short :
    P.u.map (A.atRow hi).short.hom ≫ (b.v hi).hom =
        (b.grid.row hi).tuple.hom ≫ Q.u.map (B.atRow hi).short.hom :=
  (b.exists_v hi).choose_spec.left

@[reassoc]
lemma top :
    P.u.map (A.atRow hi).top.hom ≫ (b.v hi).hom =
        (b.roof.v hi).hom ≫ Q.u.map (B.atRow hi).top.hom :=
  (b.exists_v hi).choose_spec.right

@[reassoc]
lemma short_slot (p : P.Slot S F) (q : Q.Slot S F) :
    P.u.map ((A.atRow hi).short.ar F .nil) ≫ ((b.v hi).slot p q).hom =
      ((b.grid.base.v hi).slot p q).hom ≫ Q.u.map ((B.atRow hi).short.ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.short hi)

@[reassoc]
lemma top_slot (p : P.Slot S F) (q : Q.Slot S F) :
    P.u.map ((A.atRow hi).top.ar F .nil) ≫ ((b.v hi).slot p q).hom =
      ((b.roof.v hi).slot p q).hom ≫ Q.u.map ((B.atRow hi).top.ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.top hi)

end

abbrev pair : PosSys.Bridge P Q A.pair B.pair where
  left := b.roof.left
  right := b.roof.right
  v hi := b.v hi
  edge {i j} hi hj lt := by
    have out := Outside.one X.disj hi j
    apply (A.atRow hi).pull_slot_ext (b.left hi) out (fun x hx => by
      apply (b.right hi hx).reg
      have f : Forest ([(x,i)] ++ [(i,j)]) := out.append (by simp) (by simpa)
      exact ((B.atRow hj).bundle.slot_regular f).reg (by simp [Scene.cuts]))
    · rw [b.short_slot_assoc, ← P.u.map_comp_assoc, A.transport_short,
        ← Q.u.map_comp, B.transport_short, P.u.map_comp, Category.assoc, b.short_slot,
        b.grid.base.edge_assoc, Q.u.map_comp]
    · rw [b.top_slot_assoc, ← P.u.map_comp_assoc, A.transport_top,
        ← Q.u.map_comp, B.transport_top, P.u.map_comp, Category.assoc, b.top_slot,
        b.roof.edge_assoc, Q.u.map_comp]

@[reassoc]
lemma back :
    P.u.map A.back.hom ≫ b.pair.tuple.hom =
      b.grid.base.tuple.hom ≫ Q.u.map B.back.hom :=
  b.grid.base.map b.pair A.short B.short fun _ hi => b.short hi

@[reassoc]
lemma fwd {V₁ : Bundle S C} {V₂ : Bundle S D} {g : S.Tri J}
    {A : Coeval X (PosSys.const V₁ g)} {B : Coeval Y (PosSys.const V₂ g)}
    (b : Bridge P Q A B) (e : Coinc P Q V₁ V₂)
    (eq : ∀ ⦃i⦄ (hi : i ∈ J), (b.roof.v hi).hom = e.hom) :
    P.u.map A.fwd.hom ≫ b.pair.tuple.hom =
      e.hom ≫ Q.u.map B.fwd.hom := by
  apply B.pair.pull_ext b.pair.right
  intro i hi
  rw [Category.assoc, Category.assoc, b.pair.leg_rev, ← P.u.map_comp_assoc, A.fwd_leg_hom,
    ← Q.u.map_comp, B.fwd_leg_hom, ← eq hi]
  exact b.top hi

end Bridge
end Coeval

abbrev PosSys.Bridge.const {V₁ : Bundle S C} {V₂ : Bundle S D}
    (p : P.Rigid S K) (q : Q.Rigid S K) (g : S.Tri K) (e : Coinc P Q V₁ V₂) :
    Bridge P Q (PosSys.const V₁ g) (PosSys.const V₂ g) where
  left := p
  right := q
  v _ := e
  edge _ _ _ := by simp [PosSys.const]

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
