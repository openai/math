module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste
public import OAI.NumberTheory.Langlands.BlochKato.LHom
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Local reasoning in a twist lattice

For computations with models pasted out of many finite patches, use
germs at ultrafilters on points. Germ equality at all probes reflects equality.
No choice of common refinement or support bookkeeping is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Filter

abbrev Probe (D : DivSys) := Ultrafilter (LHom D ℝ)

variable {D : DivSys} {p : Probe D} {d e : D} {ι : Type*} {s : Finset ι} {g : ι → D}

/-- Active at probe. -/
def Lit (p : Probe D) (d : D) : Prop := ∀ᶠ a in p.toFilter, 0 < a d

def Dark (p : Probe D) (d : D) : Prop := ∀ᶠ a in p.toFilter, a d = 0

lemma lit_or_dark (p : Probe D) (h : 0 ≤ d) : Lit p d ∨ Dark p d := by
  unfold Lit Dark
  rw [← Ultrafilter.eventually_or]
  exact Eventually.of_forall fun a => (a.nonneg h).lt_or_eq.imp_right Eq.symm

lemma Separate.dark (h : Separate d e) (hd : Lit p d) : Dark p e :=
  hd.mono fun a ha => by
    refine (a.nonneg h.right).antisymm' ((min_le_iff.mp ?_).resolve_left ha.not_ge)
    rw [←map_inf a d e,h,map_zero]

lemma Dark.sum (h : ∀ i ∈ s, Dark p (g i)) : Dark p (∑ i∈s,g i) := by
  unfold Dark
  filter_upwards [(eventually_all_finset s).mpr h] with a ha using
    (map_sum ..).trans (Finset.sum_eq_zero ha)

variable {M : Type} [Lattice M] [Twists M D] {x y z w : M}

/-- Equality as germs. -/
def Same (p : Probe D) (x y : M) : Prop :=
  ∃ d, 0 ≤ d ∧ Dark p d ∧ Near d x y

lemma Near.same (h : Near d x y) (u : Dark p d) : Same p x y :=
  ⟨_, le_sup_right (a:=d), u.mono (by intro a ha; simp [ha]), h.mono le_sup_left⟩

lemma Here.same (h : Here d x y) (u : Lit p d) : Same p x y := by
  obtain ⟨_,a,b⟩ := h
  exact b.same (a.dark u)

namespace Same

@[refl] lemma refl (x : M) : Same p x x :=
  ⟨_,le_rfl, Eventually.of_forall fun _ => map_zero _,.refl x⟩

@[symm] lemma symm (h : Same p x y) : Same p y x := by
  obtain ⟨_,_,a,b⟩ := h
  exact b.symm.same a

lemma both (h : Same p x y) (k : Same p z w) :
    ∃ d, 0 ≤ d ∧ Dark p d ∧ Near d x y ∧ Near d z w := by
  obtain ⟨_,hd,a,b⟩ := h
  obtain ⟨_,_,c,f⟩ := k
  exact ⟨_, hd.trans le_sup_left, a.mp (c.mono (by intros; simp_all)), b.mono le_sup_left,f.mono le_sup_right⟩

lemma trans (h : Same p x y) (k : Same p y z) : Same p x z := by
  obtain ⟨_,_,a,b,c⟩ := h.both k
  exact (b.trans c).same a

instance : Trans (@Same D M _ _ p) (Same p) (Same p) := ⟨trans⟩

lemma sup (h : Same p x y) (k : Same p z w) : Same p (x⊔z) (y⊔w) := by
  obtain ⟨_,hd,a,b,c⟩ := h.both k
  exact (b.sup c hd).same a

lemma inf (h : Same p x y) (k : Same p z w) : Same p (x⊓z) (y⊓w) := by
  obtain ⟨_,hd,a,b,c⟩ := h.both k
  exact (b.inf c hd).same a

lemma tw (h : Same p x y) (d : D) : Same p (twist d x) (twist d y) := by
  obtain ⟨_,_,a,b⟩ := h
  exact (b.tw d).same a
end Same

/-- Germwise equality reflects global equality. It even suffices to
compare germs over a separating base. -/
lemma eq_of_same {B : Set (LHom D ℝ)} (hb : B.Nonempty)
    (sep : ∀ d, (∀ a ∈ B, a d = 0) → d = 0)
    (h : ∀ p : Probe D, B ∈ p → Same p x y) :
    x = y := by
  by_contra ne
  let I := {d : D // 0 ≤ d ∧ Near d x y}
  let f (d : I) := {a ∈ B | 0 < a d}
  obtain ⟨a,ha⟩ := hb
  have : Nonempty (LHom D ℝ) := ⟨a⟩
  have : Nonempty I := by
    obtain ⟨_,hd,_,hn⟩ := h (pure a) ha
    exact ⟨_,hd,hn⟩
  have mono {d e : I} (hle : d.1 ≤ e.1) : f d ⊆ f e :=
    fun a hm => ⟨hm.1, hm.2.trans_le (a.monotone hle)⟩
  let l := ⨅ i, principal (f i)
  have : NeBot l := by
    apply iInf_neBot_of_directed
    · intro i j
      exact ⟨⟨_, le_inf i.2.1 j.2.1, i.2.2.both j.2.2 i.2.1 j.2.1⟩,
        principal_mono.mpr (mono inf_le_left), principal_mono.mpr (mono inf_le_right)⟩
    · rintro ⟨d,hd,hn⟩
      rw [principal_neBot_iff]
      by_contra h
      have z : d = 0 := sep d fun a ha =>
        le_antisymm (not_lt.mp fun hp => h ⟨a,ha,hp⟩) (a.nonneg hd)
      exact ne (Near.zero.mp (z ▸ hn))
  let p := Ultrafilter.of l
  have hp (i : I) : ∀ᶠ a in p.toFilter, a ∈ B ∧ 0 < a i :=
    le_principal_iff.mp ((Ultrafilter.of_le l).trans (iInf_le _ i))
  obtain ⟨d,hd,dk,hn⟩ := h p ((hp (Classical.ofNonempty)).mono (fun _ e => e.1))
  obtain ⟨_,⟨_,h1⟩,h2⟩ := ((hp ⟨d,hd,hn⟩).and dk).exists
  exact h1.ne h2.symm

lemma slot_cases (p : Probe D) (hn : ∀ i ∈ s, 0 ≤ g i) :
    (∀ i ∈ s, Dark p (g i)) ∨ ∃ i∈s, Lit p (g i) :=
  or_iff_not_imp_right.mpr fun h _ hi =>
    (lit_or_dark p (hn _ hi)).resolve_left fun l => h ⟨_,hi,l⟩

variable {o : M} {X : ι → M}

lemma Paste.lit (h : Paste o s g X x) {i} (hi : i ∈ s) (hl : Lit p (g i)) :
    Same p x (X i) := ((h.here i hi).same hl).symm

lemma Paste.dark (h : Paste o s g X x) (hd : ∀ i ∈ s, Dark p (g i)) :
    Same p x o := h.near.symm.same (Dark.sum hd)

end Section
end OAI.NumberTheory.Langlands.BlochKato
