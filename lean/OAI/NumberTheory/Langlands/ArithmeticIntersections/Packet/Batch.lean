module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Filter-playback of a magnified interval
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

/-- A magnified interval which, at each index, can be stretched
into a fixed base interval in such a way that rank gaps scale.
Used for both the interval of subspaces and the product interval
containing graph relations, with the same scale. -/
structure Batch (S : Space) [Zoom] (k : ℕ) where
  domain : ZIdx → Ivl S
  up : Ivl (zoom S k)
  down : Ivl S
  zRep : up.ZRep domain
  stretch : ZIdx → Cut S → Cut S
  valid : ∀ᶠ i in thinU.f, ∀ ⦃x⦄, (domain i).Has x → down.Has (stretch i x)
  scale : ∀ᶠ i in thinU.f, ∀ ⦃x y⦄, (domain i).Has x → (domain i).Has y →
    (stretch i x).gap (stretch i y) = x.gap y / zMass i ^ k

namespace Batch

variable [Zoom] {S : Space} {k : ℕ}
variable {p : Playback S} {B C : Batch S k}

/-- Relation between a cut in the magnified domain and the played-back
stretched cut. -/
def Decode (B : Batch S k) (p : Playback S) (x : Cut (zoom S k)) (x' : Cut S) : Prop :=
  ∃ X, x.ZRep X ∧ (∀ᶠ i in thinU.f, (B.domain i).Has (X i)) ∧
    p.eventual.Plays (fun i => B.stretch i (X i)) x'

variable {X : ZIdx → Cut S} {x y : Cut (zoom S k)} {x' y' : Cut S}

lemma ev_valid (hX : ∀ᶠ i in thinU.f, (B.domain i).Has (X i)) :
    ∀ᶠ i in thinU.f, B.down.Has (B.stretch i (X i)) :=
  (B.valid.and hX).mono fun _ h => h.1 h.2

lemma ev_le (hX : ∀ᶠ i in thinU.f, (B.domain i).Has (X i)) :
    ∀ᶠ i in thinU.f, B.stretch i (X i) ≤ B.down.hi :=
  (ev_valid hX).mono fun _ h => h.2

namespace Decode
variable (hx : B.Decode p x x')
include hx

lemma has : B.up.Has x :=
  let ⟨_,hx,hX,_⟩ := hx
  B.zRep.has hx hX

lemma has' (h : p.eventual.PlaysI (fun _ => B.down) B.down) : B.down.Has x' :=
  let ⟨_,_,hX,hx'⟩ := hx
  hx'.has h (ev_valid hX)

lemma gap (hy : B.Decode p y y') :
    x.gap y = ZRank.lead k (x'.gap y') := by
  obtain ⟨X,hx,hX,hx'⟩ := hx
  obtain ⟨Y,hy,hY,hy'⟩ := hy
  rw [hx.gap hy,ZRank.cls_eq_lead_iff (hx.bdd_gap hy)]
  refine (hx'.gap hy').congr' ?_
  filter_upwards [B.scale,hX,hY] with i hs hx hy using hs hx hy

lemma le_iff (hy : B.Decode p y y') : x ≤ y ↔ x' ≤ y' := by
  rw [← Cut.gap_eq_zero,hx.gap hy,ZRank.lead_eq_zero,Cut.gap_eq_zero]

lemma eq_iff (hy : B.Decode p y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff,hx.le_iff hy,hy.le_iff hx,← le_antisymm_iff]

lemma uniq (hy : B.Decode p x y') : x' = y' := (hx.eq_iff hy).mp rfl

/-- Transfer a binary operation to decoded cuts. -/
lemma transfer {D : Batch S k}
    (o : Cut S → Cut S → Cut S) {z : Cut (zoom S k)} {z' : Cut S} (hy : C.Decode p y y')
    (hz : ∀ {X Y}, x.ZRep X → y.ZRep Y → z.ZRep (fun i => o (X i) (Y i)))
    (hz' : ∀ {X Y}, p.eventual.Plays X x' → p.eventual.Plays Y y' →
      p.eventual.Plays (fun i => o (X i) (Y i)) z')
    (h : ∀ᶠ i in thinU.f, ∀ ⦃a b⦄, (B.domain i).Has a → (C.domain i).Has b →
      (D.domain i).Has (o a b) ∧
      D.stretch i (o a b) = o (B.stretch i a) (C.stretch i b)) :
    D.Decode p z z' := by
  obtain ⟨X,hx,hX,hx'⟩ := hx
  obtain ⟨Y,hy,hY,hy'⟩ := hy
  refine ⟨_,hz hx hy,?_,(hz' hx' hy').congr ?_⟩
  · filter_upwards [h,hX,hY] with i hi ha hb using (hi ha hb).1
  · filter_upwards [h,hX,hY] with i hi ha hb using (hi ha hb).2.symm

end Decode

/-- Decode a fixed raw input. -/
lemma of_fixed (hx : x.ZRep X) (hx' : p.eventual.Plays (fun _ => x') x')
    (h : ∀ᶠ i in thinU.f, (B.domain i).Has (X i) ∧ B.stretch i (X i) = x') :
    B.Decode p x x' :=
  ⟨X,hx,h.mono (fun _ => And.left), hx'.congr (h.mono fun _ h => h.2.symm)⟩

variable (F : PlayFilter S)

lemma ev_decode (hx : B.up.Has x) :
    ∀ᶠ p in F.f, ∃ y, B.Decode p x y := by
  obtain ⟨X,hx,hX⟩ := hx.exists_zRep B.zRep
  have hX := Eventually.of_forall (f := thinU.f) hX
  exact (F.ev_bdd (ev_le hX)).mono fun _ => Exists.imp fun _ hy => ⟨X,hx,hX,hy⟩

/-- If the magnified cut has support in s and stretching commutes with
permutations fixing s, then we can also request decoding supported in s.
The representatives may initially need a larger support. -/
lemma ev_supports (hx : B.up.Has x) {s : Set Wire} (hs : Local s) (hsx : Supports s x)
    (h : ∀ g : Sym, (∀ w ∈ s, g • w = w) →
      ∀ᶠ i in thinU.f, ∀ ⦃a⦄, (B.domain i).Has a →
        (B.domain i).Has (g • a) ∧ B.stretch i (g • a) = g • B.stretch i a) :
    ∀ᶠ p in F.f, ∃ y, B.Decode p x y ∧ Supports s y := by
  obtain ⟨X,hx,hX⟩ := hx.exists_zRep B.zRep
  have hX := Eventually.of_forall (f := thinU.f) hX
  have hsupp : Supported (fun i => B.stretch i (X i)) :=
    (supported_pi ((Cardinal.mk_le_aleph0 ..).trans Cardinal.aleph0_le_continuum)).mpr
      fun _ => Cut.supported _
  obtain ⟨t,ht,htX⟩ := hsupp
  obtain ⟨g,hg,hw⟩ := hs.exists_shake ht
  filter_upwards [F.ev_bdd_supported ht (ev_le hX) (.of_forall htX.apply),
    F.ev_bdd_smul g (ev_le hX)] with p hys hyg
  obtain ⟨y,hy,hyt⟩ := hys
  obtain ⟨y',hy',hy'g⟩ := hyg
  obtain rfl := Playback.unique hy hy'
  have dy : B.Decode p x y := ⟨X,hx,hX,hy⟩
  have dg : B.Decode p (g • x) (g • y) := by
    refine ⟨_,hx.smul g,?_,hy'g.congr ?_⟩
    · filter_upwards [h g hg,hX] with i hi hx using (hi hx).1
    · filter_upwards [h g hg,hX] with i hi hx using (hi hx).2.symm
  rw [hsx _ hg] at dg
  exact ⟨_,dy,hyt.shake ht hw (dg.uniq dy)⟩

end Batch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
