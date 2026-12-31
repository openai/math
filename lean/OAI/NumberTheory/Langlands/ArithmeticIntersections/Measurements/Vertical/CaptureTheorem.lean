module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post.PostBreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.PostLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ledger

/-!
# Existence of atlases
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal Filter Capture

variable [Engine]
variable {p : ℕ} [Fact p.Prime] {N M V : Type} [Nontrivial N] [Finite M] [Finite V]
variable (a : Apt N) (B : V → Set M) {cut : V → Cell Plane}

private lemma leaf (F : ∀ j, Plan (cut j)) (c : LocalScene p N) (m : ℕ) :
    ∃ z : Capture c M V, z.Valid 0 id m ∧ Printed c z.K ∧ ∀ j, ∃ Y : (F j).I → Signal p M,
      z.K.Badges c.frame a 0 m (F j) (bit (B j)) Y ∧ z.x j = Y (F j).target := by
  -- Break all bits in the outer stage over the same sample.
  let D : Stage p N (.fixed M) :=
    ⟨.of atTop,id,tendsto_id.mono_left (Ultrafilter.of_le _),fun _ => c,fun _ => 1⟩
  let u : World D := ⟨fun _ => ledger c 0 id,.of_forall fun _ => good_ledger⟩
  have hu : u.Ledger 0 id := .of_forall fun _ => .refl _
  let s : D.post.W := ⟨u,.of_forall fun _ => printed_empty.add program_slate⟩
  let := post_law D
  obtain ⟨model,g⟩ := Assembly.Theorem.model D.post
  obtain ⟨v,hv,h⟩ := Post.exists_ahead (eventually_all.mpr fun j =>
    Post.broken (w := s) model a (F j) (hu.val (B j)))
  choose Y hY using h
  -- Cash in finite certificates, take an actual component.
  have cert := eventually_all.mpr fun j => Post.badges (w := v) (hY j) m
  obtain ⟨w,hw,k⟩ := Post.exists_ahead (Post.route_iff.mp cert)
  obtain ⟨n,⟨lo,hb⟩,cert,p⟩ :=
    ((Post.visit_trans hv hw (1/(m+1:ℝ)) (by positivity)).and (k.and w.property)).exists
  exact ⟨⟨w.val.k n,fun j => Y j (F j).target n,lo⟩,
    ⟨hb,fun j => ((cert j).badge _).live⟩,p,fun j => ⟨_,cert j,rfl⟩⟩

private lemma atlas (p : ℕ) [Fact p.Prime] (hc : ∀ j, (cut j).CompactVert) :
    Nonempty (Atlas p a B cut) := by
  let F (j) := (Plan.exists (hc j)).some
  choose z hv hp cert using leaf (p := p) a B F
  refine ⟨⟨z,hv,hp,?_⟩⟩
  intro L Ω Ls κ _ _ D w t f e m hm z' hs j
  have hl : w.Ledger t f :=
    hs.mono fun n h => ((hv ..).place t (f ∘ κ n) (e n)).sub.trans h
  choose y hy he using fun n => cert (D.c n) (m n) j
  let Y (i) : Raw p Ls := fun n => Kit.relay (f ∘ κ n) (e n) (y n i)
  have eq : (fun n => (z' n).x j) = Y (F j).target :=
    funext fun n => congrArg (Kit.relay (f ∘ κ n) (e n)) (he n)
  rw [eq]
  refine World.Broken.means (a := a) (Yp := Y) (b := -1) (F := F j) ?_ (hl.means (B j))
  refine World.broken_of_badges (hl.means (B j)).live hm ?_
  filter_upwards [hs,w.good] with n h hg
  have hi : Kit.Install _ _ t (f ∘ κ n) (e n) := ⟨(hv ..).good,h,hg⟩
  have k := hi.badges (hy n)
  rw [Kit.relay_bit] at k
  exact k

public theorem captureAPI : CaptureAPI where
  capture p _ a B _ hc := atlas a B p hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
