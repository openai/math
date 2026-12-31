module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Dock

/-!
# Adding requests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

/-- Append one powers request, leaving oscillators unchanged. -/
def ask (P : Page s p N L) (d : Demand s p N L) : Page s p N L :=
  { P with wants := P.wants ++ [d] }

section

variable {P : Page s p N L} {d : Demand s p N L}

lemma ask_good (hg : P.Good) (hd : d.Legit P.osc) : (ask P d).Good := by
  refine ⟨hg.valid, fun d' hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact hg.legit _ hm
  · rw [List.mem_singleton.mp hm]; exact hd

lemma sub_ask : P.Sub (ask P d) :=
  ⟨.refl _, List.prefix_rfl, ⟨_, rfl⟩⟩

lemma kit_ask (f : Frame s) :
    (ask P d).kit f = (P.kit f).add (d.stock f) := by
  simp [Page.kit, ask, Kit.add, allStock_append, allStock_cons, Set.union_assoc]

end

variable {c : LocalScene p N} {P : Page c.s p N L} (u : Dock c o P)
variable {S : Sale o c.s p N L}

lemma dock_good (hp : P.Good) {d : Demand c.s p N L} (hd : d.Legit P.osc) :
    (ask u.H (d.pull u.g)).Good :=
  ask_good u.good ((hd.pull _).extend u.sub.osc
    (hp.pull _).valid.toValid u.good.valid.toValid)

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
