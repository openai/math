module

public import OAI.NumberTheory.BSD.C02.Spray.Basic
public import OAI.NumberTheory.BSD.C02.Studio.Panel

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter Topology

universe u
variable {I : Type u} {K S : Type}

namespace Tiny

variable {U : Ultrafilter I} {x y : I → Set Arena2}

lemma mono (hy : Tiny U y) (h : ∀ᶠ i in U, x i ⊆ y i) : Tiny U x := by
  intro ε hε
  filter_upwards [h, hy ε hε] with i hx hy s hs
  exact hy s (hx hs)

lemma union (hx : Tiny U x) (hy : Tiny U y) : Tiny U (fun i => x i ∪ y i) := by
  intro ε hε
  filter_upwards [hx ε hε, hy ε hε] with i hx hy s hs
  exact Or.elim hs (hx s) (hy s)

lemma zero (U : Ultrafilter I) : Tiny U (fun _ => {0}) := by
  intro ε hε
  filter_upwards with i s hs
  rw [Set.mem_singleton_iff.mp hs, norm_zero]
  exact hε.le

lemma of_centered (h : ∀ᶠ i in U, x i ⊆ {0}) : Tiny U x := (zero U).mono h

end Tiny

namespace Spray

variable {A B : Slot}

abbrev MatchLE [Zero K] (x y : Spray K B A) : Prop := x.fmt.MatchLE y.fmt x.val y.val

/-- Obtained by an ordinary matrix (dependence on the row and extra letters forbidden). -/
def By [Field K] (x y : Spray K B A) (m : Matrix x.fmt y.fmt K) : Prop :=
  ∀ j b r, x.val j b r = ∑ k, m j k * y.val k b r

end Spray

/-- Auxiliary sites for tagging a join. -/
structure Tags (U : Ultrafilter I) where
  sites : I → Finset Arena2
  ne : ∀ i, (sites i).Nonempty
  tiny : Tiny U (fun i => sites i)

instance {U : Ultrafilter I} : Zero (Tags U) :=
  ⟨⟨fun _ => {0}, fun _ => Finset.singleton_nonempty 0,
    .of_centered <| .of_forall fun _ => by simp⟩⟩

namespace Mist

variable {U : Ultrafilter I} {C B : Slot} {A D : Row I}

@[implicit_reducible]
def core (U : Ultrafilter I) (D : Row I)
    (w : ∀ i, D i → ℝ) (t : ∀ i, D i → B → A i → K) : Mist U K B A where
  val i := .core (D i) (w i) (t i)
  near := Tiny.of_centered (.of_forall fun _ => Format.supp_atom ..)

instance [Zero K] : Zero (Mist U K B A) :=
  ⟨⟨fun _ => 0, Tiny.of_centered (.of_forall fun _ =>
    (show (1 : Format Arena2).supp ⊆ {0} by simp))⟩⟩

@[implicit_reducible]
def origin (U : Ultrafilter I) (K : Type) [Zero K] [One K] (B : Slot) (A : Row I) :
    Mist U K B A where
  val i := .origin K B (A i)
  near := Tiny.of_centered (.of_forall fun _ => Format.supp_atom ..)

@[implicit_reducible]
def shift (s : I → ℝ) (x : Mist U K B A) : Mist U K B A where
  val i := .shift (s i) (x i)
  near := x.near

@[implicit_reducible]
def reindex (e : Row.Iso A D) (x : Mist U K B A) : Mist U K B D where
  val i := .reindex (e i) (x i)
  near := x.near

@[implicit_reducible]
def remap (e : B ≃ C) (x : Mist U K B A) : Mist U K C A where
  val i := .remap e (x i)
  near := x.near

@[implicit_reducible]
def kron [Mul K] (x : Mist U K B A) (y : Mist U K C D) : Mist U K (B*C) (A*D) where
  val i := .kron (x i) (y i)
  near := (Tiny.union x.near y.near).mono (.of_forall fun _ => (Format.supp_mul ..).subset)

@[implicit_reducible]
def post [Mul K] [AddCommMonoid K] (m : ∀ i, Matrix (D i) (A i) K) (x : Mist U K B A) :
    Mist U K B D where
  val i := .post (m i) (x i)
  near := x.near

@[implicit_reducible]
def merge (t : Tags U) (x y : Mist U K B A) : Mist U K B A where
  val i := .merge (t.sites i) (t.ne i) (x i) (y i)
  near := (Tiny.union t.tiny (Tiny.union x.near y.near)).mono
    (.of_forall fun _ => (Format.supp_direct ..).subset)

def Centered (x : Mist U K B A) : Prop :=
  ∀ᶠ i in U, (x i).fmt.supp ⊆ {0}

variable [Field K]

/-- Ordinary leg operation at bounded cost; used at center. -/
def Gets (a : Atmos I K) (x y : Mist a.U K B A) (b : ℝ) : Prop :=
  ∀ r : ℝ, b < r → ∀ᶠ i in a.U,
    ∃ m, (x i).By (y i) m ∧
      Format.Bounds (y i).fmt (x i).fmt (a.tariff i).scalar m r

def Compare (a : Atmos I K) (x : Mist a.U K B A) (b : ℝ) : Prop :=
  x.Centered ∧ x.Gets a (origin ..) b ∧ (origin ..).Gets a x b

end Mist

variable [Field K] [CharZero K]

/-- A reading of internal row tensors in the row poset. -/
structure Read (a : Atmos I K) [a.Air] (C : Catalog S) where
  P : Panel a C
  emit (R : Rack C) {A : Row I} : Mist a.U K R.slot A → P.T R A
  emit_match (R : Rack C) {A} {x y : Mist a.U K R.slot A} :
    (∀ᶠ i in a.U, (x i).Match (y i)) → emit R x = emit R y
  emit_matchLE (R : Rack C) {A} {x y : Mist a.U K R.slot A} :
    (∀ᶠ i in a.U, (x i).MatchLE (y i)) → emit R x ≤ emit R y
  emit_origin (R : Rack C) (A) :
    emit R (.origin a.U K R.slot A) = P.o R A
  emit_zero (R A) :
    emit R (A := A) 0 = ⊥
  emit_shift (R : Rack C) {A} (x : Mist a.U K R.slot A) {s t} (hs : Tendsto s a.U (𝓝 t)) :
    emit R (x.shift s) = P.shift (emit R x) t

  emit_kron (R T : Rack C) {A D} (x : Mist a.U K R.slot A) (y : Mist a.U K T.slot D) :
    emit (R*T) (x.kron y) = P.ten (emit R x) (emit T y)
  emit_merge (R : Rack C) {A} (t : Tags a.U) (x y : Mist a.U K R.slot A) :
    emit R (x.merge t y) = emit R x ⊔ emit R y
  emit_post (R : Rack C) {A D} (m : Mat a D A) (x : Mist a.U K R.slot A) :
    emit R (x.post m) = P.post m (emit R x)
  emit_reindex (R : Rack C) {A D} (e : Row.Iso A D) (x : Mist a.U K R.slot A) :
    emit R (x.reindex e) = P.post (Mat.perm a e) (emit R x)
  emit_remap {R T A} (e : Rack.Iso R T) (x : Mist a.U K R.slot A) :
    emit T (x.remap e.perm) = P.via e (emit R x)

  emit_center_le (R : Rack C) {A} {x y : Mist a.U K R.slot A} {b} :
    x.Centered → y.Centered → x.Gets a y b → emit R x ≤ P.shift (emit R y) b

end OAI.NumberTheory.BSD.C02
