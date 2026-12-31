module

public import OAI.NumberTheory.Langlands.ThroughBlend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots

/-!
# Bands and slot inputs for disk displays

A `Shot` is a family of centers and thicknesses for slot evaluation. Arbitrary
padding on the left is allowed. The padded slot must give a valid Brew wire
with positive rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Filter
open scoped Topology

/-- Tilt radius c and annulus c < val ≤ C. -/
structure Band (D : DiskChart) where
  c : ℝ
  C : ℝ
  pos : 0 < c
  lt : c < C

namespace Band

variable {D : DiskChart} (a : Band D)

/-- A legal endpoint. -/
abbrev End := {z : D.Pt // D.val z ∈ Set.Ioc a.c a.C}

/-- Family of endpoints. -/
abbrev Ends (I : Type) := I → a.End

@[instance_reducible]
def g : UFrame D.Pt := D.gauss a.c

lemma ae : ∀ᶠ z in a.g.f, D.val z ∈ Set.Ioc a.c a.C :=
  D.sample a.c a.pos (Ioc_mem_nhdsGT a.lt)

instance : Nonempty a.End := by
  obtain ⟨z,hz⟩ := a.ae.exists
  exact ⟨⟨z,hz⟩⟩

end Band

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable (S : Slots B D V) (a : Band D) (U : UFrame I)

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "SlotsU" => U.brew fun _ => Sea
local notation "peek" => U.pass fun _ => B

/-- Slot input, indexed by the padding wire family. -/
structure Shot (K : I → (Sea).N) where
  z : a.Ends I
  t : I → ℝ
  tpos (i : I) : 0 < t i
  scale : ℝ
  pos : 0 < scale
  tends : Tendsto (fun i => (Sea).W.rank (K i ⊗ₒ S.T (t i))) U.f (𝓝 scale)

namespace Shot

variable {S a U} {K : I → (V.brew fun _ => B).N}
variable (s t : Shot S a U K)

@[instance_reducible]
def reindex {J : Type} {W : UFrame J} (r : W.Reindex U) :
    Shot S a W (fun j => K (r j)) where
  z j := s.z (r j)
  t j := s.t (r j)
  tpos _ := s.tpos _
  scale := s.scale
  pos := s.pos
  tends := s.tends.comp r.tendsto

lemma bound :
    ∃ c, ∀ᶠ i in U.f, (Sea).W.rank (K i ⊗ₒ S.T (s.t i)) ≤ c := by
  obtain ⟨b,hb⟩ := exists_gt s.scale
  exact ⟨b,s.tends.eventually (ge_mem_nhds hb)⟩

/-- Padded slot. -/
@[instance_reducible]
def wire : (SlotsU).N := U.feed _ _ s.bound

lemma rank : (SlotsU).W.rank s.wire = s.scale :=
  tendsto_nhds_unique (U.tendsto_brew_rank _ s.wire) s.tends

@[instance_reducible]
def F [Blend] : AF (Low).N (SlotsU).N :=
  (U.tint B V).F.toAF.seq (tLeft s.wire)

/-- From s to t, using center of t; crossing edge. -/
def cut : (SlotsU).W.Mat s.wire t.wire :=
  U.bmat _ s.wire t.wire fun i =>
    (Sea).R.active.wl (K i) (S.cut a.c (.fixed (t.z i)) (s.t i) (t.t i))

/-- From s to t (same center). -/
def ins : (SlotsU).W.Mat s.wire t.wire :=
  U.bmat _ s.wire t.wire fun i =>
    (Sea).R.active.wl (K i) (S.ins a.c (.fixed (s.z i)) (s.t i) (t.t i))

def cellEval (i : I) (X Y : B.N) (f : D.Pt → B.W.Mat X Y) :
    (Sea).W.Mat ((K i ⊗ₒ S.T (s.t i)) ⊗ₒ V.bconst B X)
      ((K i ⊗ₒ S.T (s.t i)) ⊗ₒ V.bconst B Y) :=
  (Sea).W.wire.map (tAssoc _ _ _).hom ≫ₐ
    (Sea).R.active.wl (K i) (S.eval a.c (.fixed (s.z i)) (s.t i) f) ≫ₐ
    (Sea).W.wire.map (tAssoc _ _ _).inv

/-- Center crossing condition through d. -/
def Cross (d : ℝ) : Prop :=
  ∀ i, t.t i ≤ s.t i ∧ (s.z i = t.z i ∨
    ∃ q, D.Close (s.z i) (t.z i) q ∧ d ≤ (q - a.c) * (s.t i - t.t i))

end Shot

variable (D B)

abbrev Script (X Y : (Low).N) :=
  ∀ i, D.Pt → B.W.Mat (peek i X) (peek i Y)

variable {S a B D U}
variable {X Y : (U.brew fun _ => B).N}

namespace Script

def endpoint (f : Script B D U X Y) (z : a.Ends I) : (Low).W.Mat X Y :=
  U.bmat _ X Y fun i => f i (z i)

def ambient [Blend] (f : Script B D U X Y) (b : Band D) :
    (U.brew fun _ => b.g.brew fun _ => B).W.Mat
      ((U.tint B b.g).F X) ((U.tint B b.g).F Y) :=
  U.bmat _ _ _ fun i => b.g.bmat _ (b.g.bconst B (peek i X))
    (b.g.bconst B (peek i Y)) (f i)

def slot [Blend] (f : Script B D U X Y) {K : I → (Sea).N} (s : Shot S a U K) :
    (SlotsU).W.Mat (s.F X) (s.F Y) :=
  U.bmat _ (s.F X) (s.F Y) fun i => s.cellEval i _ _ (f i)

end Script
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
