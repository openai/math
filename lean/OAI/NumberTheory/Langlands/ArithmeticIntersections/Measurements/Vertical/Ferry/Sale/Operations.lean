module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Extra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Translate

/-!
# Sale operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

namespace Sale

variable (S T : Sale o s p N L)

def single (P : Page s p N L) (h : P.Good) (r : ℝ := 0) : Sale o s p N L :=
  ⟨P, h, .one, .one, r⟩

def empty : Sale o s p N L :=
  .single ⟨.empty, [], []⟩ ⟨Osc.good_empty, by simp⟩

def record (x : Book N) [Finite M] (v : L → M) : Sale o s p N L :=
  .single ⟨.empty, [.symbol x v], []⟩ ⟨Osc.good_empty, by simp⟩

def pull (g : M → L) : Sale o s p N M :=
  ⟨_, S.good.pull g, _, S.extra.pull g, S.norm⟩

def rename (e : Equiv.Perm Var) : Sale o s p N L :=
  ⟨_, S.good.rename e, _, S.extra.rename S.good.valid.toValid e, S.norm⟩

def vert (t : ℝ) : Sale o s p N L :=
  ⟨_, S.good.vert t, _, S.extra.vert t, S.norm⟩

abbrev Fresh := S.page.Fresh T.page

def append (hf : S.Fresh T) : Sale o s p N L :=
  have hg := Page.Fresh.good hf S.good T.good
  have hc := Osc.compat_of_disjoint hf
  ⟨_, hg, S.pin.pair T.pin, .pair
     (S.extra.extend Osc.sub_union_left S.good.valid.toValid hg.valid.toValid)
     (T.extra.extend hc.sub_union_right T.good.valid.toValid hg.valid.toValid),
   S.norm + T.norm⟩

lemma exists_fresh : ∃ e, S.Fresh (T.rename e) :=
  S.page.exists_fresh T.page

lemma fresh_record [Finite M] (x : Book N) (v : L → M) : (record x v).Fresh S := by
  simp [Fresh, Page.Fresh, record, single]

variable (f : Frame s)

lemma kit_empty : (empty : Sale o s p N L).kit f = .empty := by
  simp [kit, Page.kit, empty, single, Kit.empty]

lemma kit_record [Finite M] (x : Book N) (v : L → M) :
    (record x v : Sale o s p N L).kit f = Kit.empty.add (slate x v) := by
  simp [kit, Page.kit, record, single, allStock_cons, Icon.stock, Kit.add]

lemma kit_pull (g : M → L) : (S.pull g).kit f = (S.kit f).pull g :=
  Page.kit_pull ..

lemma kit_rename (e : Equiv.Perm Var) : (S.rename e).kit f = (S.kit f).rename e :=
  Page.kit_rename ..

lemma kit_vert (t : ℝ) : (S.vert t).kit f = (S.kit f).shift t :=
  Page.kit_vert ..

lemma kit_append (h) : (S.append T h).kit f = (S.kit f).union (T.kit f) :=
  Page.kit_append ..

lemma kit_good : (S.kit f).Good := S.good.kit f

lemma legal : S.pin.Legal (S.kit f).osc := S.extra.legal

variable {S f}

lemma extra_pin {g : M → L} {H : Kit s p N M}
    (h : H.Good) (hs : ((S.kit f).pull g).Sub H) :
    Extra o H.osc (S.pin.pull g) :=
  (S.extra.pull g).extend hs.osc ((S.kit_good f).pull g).toValid h.toValid

end Sale

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
