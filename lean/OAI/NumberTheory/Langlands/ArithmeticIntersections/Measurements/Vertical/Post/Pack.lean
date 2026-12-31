module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Unpack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post.WorldGeneric

/-!
# Mailing finite certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Post

open Assembly World Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {u v w : D.post.W}
variable {a : Apt N} {t b : ℝ}
open Oscillator Literal

def route (w : D.post.W) : Filter (Visit D) :=
  (ahead w).bind fun v => D.U.toFilter.map fun n => ⟨n,v.val.k n⟩

lemma route_iff {P : Visit D → Prop} :
    (∀ᶠ i in route w, P i) ↔ ∀ᶠ v in ahead w, ∀ᶠ n in D.U, P ⟨n,v.val.k n⟩ := Iff.rfl

variable {Z : Raw p Ls} {d : ℝ}

lemma deliver {S : D.Basket} (h : w.val.Has S)
    (hp : ∀ᶠ n in D.U, Program (D.c n) (w.val.k n) (S n)) :
    ∀ᶠ i in route w, S i.n ⊆ i.k.stock := by
  rw [route_iff]
  refine ahead_iff.mpr fun v hv => ?_
  have h' := h.extend (visit_le hv)
  have k : ∀ᶠ n in D.U, Program (D.c n) (v.val.k n) (S n) := by
    filter_upwards [hp,w.val.good,v.val.good,World.sub (visit_le hv)] with _ p g g' s
    exact p.extend s g g'
  let u : D.post.W := ⟨v.val.add _ h'.legal,prints_add k v.property⟩
  refine ⟨u,h'.add,fun z hz => ?_⟩
  exact (World.sub (visit_le hz)).mono fun _ s _ hx => s.stock (Or.inr hx)

lemma visible {I : Set ℝ} (h : w.val.Sight I Z) (m : ℕ) :
    ∀ᶠ i in route w, ∀ t ∈ I, |t| ≤ m → i.k.Live t (Z i.n) :=
  route_iff.mpr ((ahead_le w).mono fun _ hu => h.extend hu m)

variable [Process] [Helpers]

lemma stock (h : w.val.Val t Z b) (hd : d < b) :
    ∀ᶠ i in route w, i.k.Full (D.c i.n).frame (0,t) (Z i.n) d :=
  deliver (h.full _ hd) (h.live.isOpen.mono fun _ e => .span _ e _)

variable [RawLaw] [Nontrivial N]

lemma badge {s} (h : w.val.Pin a 0 0 s Z) (m : ℕ) :
    ∀ᶠ i in route w, i.k.Badge (D.c i.n).frame a 0 m s (Z i.n) := by
  simp only [Kit.badge_iff,eventually_and,eventually_all_finset]
  refine ⟨route_iff.mpr ((ahead_le w).mono fun _ hu =>
      h.val.live.liveAt.extend hu),stock h.val (by norm_num),
    fun c hc => ?_,fun c hc => ?_,fun c hc j _ => ?_,fun c hc j _ => ?_,
    fun f hf j _ k _ => ?_⟩
  · filter_upwards [visible (h.right c hc).2 m] with _ g u hu
    exact g _ (by simpa using hu.1) (by simpa [abs_of_nonneg hu.1] using hu.2)
  · filter_upwards [visible (h.left c hc).2 m] with _ g u hu
    exact g _ (by simpa using hu.1) (by simpa [abs_of_nonneg hu.1] using hu.2)
  · exact stock ((h.right c hc).1 _ (by simp)) (by linarith)
  · exact stock ((h.left c hc).1 _ (by simp)) (by linarith)

  · have hr := secured_raySite_iff.mp
      ((h.val.secured a).along h.val.1 (h.ray f hf) (Nat.cast_nonneg j))
    filter_upwards [deliver (hr (-1+j*f.2) (by linarith) (fine k))
      (h.val.live.isOpen.mono fun _ e => .step _ e _ _)] with i g
    exact g (Set.mem_singleton _)

lemma badges {C} {F : Capture.Plan C} {Y} (h : w.val.Broken a 0 0 F Z Y) (m : ℕ) :
    ∀ᶠ i in route w, i.k.Badges (D.c i.n).frame a 0 m F (Z i.n) (fun j => Y j i.n) := by
  simp only [Kit.badges_iff,eventually_and,eventually_all_finset]
  refine ⟨eventually_all.mpr (fun j => badge (h.pin j) m),fun j _ => ?_⟩
  simpa using stock (h.rest (j + 1)) (lt_add_one (j:ℝ))

end Post

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
