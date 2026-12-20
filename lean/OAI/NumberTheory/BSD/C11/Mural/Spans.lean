module
public import OAI.NumberTheory.BSD.C11.Mural.Tracks
public import OAI.NumberTheory.BSD.Cat.Diag

/-! # Present and construct the graphs using spans -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {C : Stage} {X Y X' Y' : C.Obj}

namespace Mural

variable (m : Mural ι X Y)

theorem diag : Diag m.pin := by
  let := Fintype.ofFinite ι
  exact ⟨m.ortho.sq, fun _ _ h => m.ortho.mul h, by rw [finsum_eq_sum_of_fintype, sum_pin]⟩

section

variable {S T : C.Obj}

/-- The span factors through the painting graph. -/
def Marks (i : ι) (a : S ⟶ₒ X) (b : S ⟶ₒ Y) : Prop :=
  ∀ s, m.Ink i (a s) (b s)

/-- A presentation of the graph (at one cell). -/
structure Presents (i : ι) (a : S ⟶ₒ X) (b : S ⟶ₒ Y) : Prop where
  marks : m.Marks i a b
  dom : a.range = m.net.hi i

theorem presents (i : ι) : m.Presents i (m.net.hi i).incl (m.paint i) :=
  ⟨m.ink_paint i, Cut.range_incl _⟩

variable {m} {i : ι} {a : S ⟶ₒ X} {b : S ⟶ₒ Y}

theorem Tracks.marks {n : Mural κ X' Y'} {e f g}
    (h : m.Tracks n e f g) (h' : m.Marks i a b) :
    n.Marks (e i) (f ∘ₒ a) (g ∘ₒ b) :=
  fun s => h (h' s)

namespace Marks

theorem comp (h : m.Marks i a b) (u : T ⟶ₒ S) :
    m.Marks i (a ∘ₒ u) (b ∘ₒ u) :=
  fun t => h (u t)

theorem dom_le (h : m.Marks i a b) : a.range ≤ m.net.hi i :=
  Hom.map_le.mpr fun s _ => (h s).mem_hi

def lift (h : m.Marks i a b) : S ⟶ₒ (m.net.hi i).sub :=
  a.restrict _ h.dom_le

theorem incl_lift (h : m.Marks i a b) :
    (m.net.hi i).incl ∘ₒ h.lift = a := rfl

theorem paint_lift (h : m.Marks i a b) :
    m.paint i ∘ₒ h.lift = b :=
  Hom.ext fun s => (m.ink_paint i (h.lift s)).unique (h s)

theorem ker (h : m.Marks i a b) :
    b.ker = a.comap (m.net.lo i) := by
  ext s
  rw [Hom.mem_ker, Hom.mem_comap, ← m.ker_ink]
  exact ⟨fun e => e ▸ h s, fun t => (h s).unique t⟩

theorem apply_map (h : m.Marks i a b) (U) :
    m.apply i (a.map U) = b.map U := by
  ext y
  rw [m.mem_apply, Hom.mem_map]
  constructor
  · rintro ⟨x,hx,t⟩
    obtain ⟨s,hs,rfl⟩ := Hom.mem_map.mp hx
    exact ⟨s,hs,(h s).unique t⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨_,a.map_mem hs,h s⟩

end Marks

namespace Presents

theorem lift_surjective (h : m.Presents i a b) : Function.Surjective h.marks.lift := by
  intro x
  obtain ⟨s,e⟩ := Hom.mem_range.mp (h.dom.ge ((m.net.hi i).incl_mem x))
  exact ⟨s,(m.net.hi i).incl_injective e⟩

theorem ink_iff (h : m.Presents i a b) {x y} :
    m.Ink i x y ↔ ∃ s, a s = x ∧ b s = y := by
  constructor
  · intro t
    obtain ⟨s,rfl⟩ := Hom.mem_range.mp (h.dom.ge t.mem_hi)
    exact ⟨s,rfl,(h.marks s).unique t⟩
  · rintro ⟨s,rfl,rfl⟩; exact h.marks s

theorem range (h : m.Presents i a b) : b.range = m.piece i := by
  simpa only [Hom.map_top, h.dom, apply_hi] using (h.marks.apply_map ⊤).symm

theorem comp (h : m.Presents i a b) {u : T ⟶ₒ S} (hu : Function.Surjective u) :
    m.Presents i (a ∘ₒ u) (b ∘ₒ u) :=
  ⟨h.marks.comp u, by rw [Hom.range_comp, Hom.range_eq_top.mpr hu, Hom.map_top, h.dom]⟩

theorem apply_eq (h : m.Presents i a b) (U) :
    m.apply i U = b.map (a.comap U) := by
  rw [← h.marks.apply_map, Hom.map_comap, h.dom]
  exact eq_of_forall_ge_iff fun _ => by
    rw [m.apply_le, m.apply_le, ← inf_assoc, inf_idem]

theorem back_eq (h : m.Presents i a b) (V) :
    m.back i V = a.map (b.comap V) := by
  ext x
  rw [m.mem_back, Hom.mem_map]
  simp only [h.ink_iff]
  exact ⟨by rintro ⟨_,hy,s,rfl,rfl⟩; exact ⟨s,hy,rfl⟩,
         by rintro ⟨s,hs,rfl⟩; exact ⟨_,hs,s,rfl,rfl⟩⟩

theorem tracks_cell (h : m.Presents i a b)
    {n : Mural κ X' Y'} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {j : κ}
    (h' : n.Marks j (f ∘ₒ a) (g ∘ₒ b)) {x y} (t : m.Ink i x y) :
    n.Ink j (f x) (g y) := by
  obtain ⟨s,rfl,rfl⟩ := h.ink_iff.mp t
  exact h' s

end Presents

end

/-! ## Constructing framed gradings -/

variable {S : ι → C.Obj}

/-- Span data for constructing a mural with net N, presentations (a, b)
and output projectors p. -/
structure Plan (N : Net ι X.Cut) (a : ∀ i, S i ⟶ₒ X) (b : ∀ i, S i ⟶ₒ Y)
    (p : ι → Y ⟶ₒ Y) : Prop where
  dom (i) : (a i).range = N.hi i
  ker (i) : (b i).ker = (a i).comap (N.lo i)
  diag : Diag p
  range (i) : (b i).range = (p i).range

theorem plan : Plan m.net (fun i => (m.net.hi i).incl) m.paint m.pin :=
  ⟨fun _ => Cut.range_incl _, fun i => (m.presents i).marks.ker, m.diag,
    fun i => (m.range_paint i).trans (m.range_pin i).symm⟩

namespace Plan
variable {N : Net ι X.Cut} {a : ∀ i, S i ⟶ₒ X} {b : ∀ i, S i ⟶ₒ Y} {p : ι → Y ⟶ₒ Y}

private theorem descend_aux {T : C.Obj} (f : T ⟶ₒ X) (g : T ⟶ₒ Y)
    (hf : Function.Surjective f) (hk : f.ker = g.ker) :
    ∃ c : X ⟶ₒ Y, Function.Injective c ∧ c.range = g.range ∧ ∀ t, c (f t) = g t := by
  let e := (f.quotIso hf hk).symm.trans g.isoRange
  refine ⟨g.range.incl ∘ₒ e.hom, g.range.incl_injective.comp e.injective, ?_, fun t => ?_⟩
  · simp [Hom.range_comp]
  · rw [Hom.comp_apply, Iso.hom_apply, Iso.trans_apply, ← f.quotIso_proj hf hk t,
      Iso.symm_apply_apply, Hom.isoRange_proj, Hom.incl_toRange]

omit [Finite ι] in
private theorem descend (h : Plan N a b p) (i : ι) :
    ∃ c : N.cell i ⟶ₒ Y, Function.Injective c ∧ c.range = (p i).range ∧
      ∀ t, ∃ u, (N.hi i).incl u = a i t ∧ c ((N.lo i).cls _ u) = b i t := by
  let q := (a i).restrict _ (h.dom i).le
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨t,ht⟩ := Hom.mem_range.mp ((h.dom i).ge ((N.hi i).incl_mem x))
    exact ⟨t,(N.hi i).incl_injective ht⟩
  let f := (N.lo i).cls _ ∘ₒ q
  have hk : f.ker = (b i).ker := by
    rw [h.ker]
    ext t
    rw [Hom.mem_ker, Hom.comp_apply, Cut.cls_eq_zero]
    rfl
  obtain ⟨c,hc,hr,hct⟩ := descend_aux f (b i) ((Cut.cls_surjective _ _).comp hq) hk
  exact ⟨c,hc,hr.trans (h.range i),fun t => ⟨q t,rfl,hct t⟩⟩

omit [PartialOrder ι] in
private theorem assemble [DecidableEq ι] (hp : Diag p) (c : ∀ i, S i ⟶ₒ Y)
    (hc : ∀ i, Function.Injective (c i)) (hr : ∀ i, (c i).range = (p i).range) :
    ∃ e : C.pi S ≅ₒ Y, (∀ i x, e (single S i x) = c i x) ∧
      ∀ i x, p i (e x) = c i (x i) := by
  let := Fintype.ofFinite ι
  let f := ∑ i, c i ∘ₒ eval S i
  have fx (x : C.pi S) : f x = ∑ i, c i (x i) := by simp [f]
  have fs (i) (x) : f (single S i x) = c i x := by
    rw [fx, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), single_apply_same]
    intro j _ hj; simp [hj]
  have mem (i) (x) : c i x ∈ (p i).range := (hr i).le (Hom.range_mem _ x)
  have proj (i) (x : C.pi S) : p i (f x) = c i (x i) := by
    rw [fx, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨y,e⟩ := Hom.mem_range.mp (mem i (x i))
      rw [← e, ← Hom.mul_apply, hp.idem]
    · intro j _ hj
      obtain ⟨y,e⟩ := Hom.mem_range.mp (mem j (x j))
      rw [← e, ← Hom.mul_apply, hp.orth (Ne.symm hj), Hom.zero_apply]
  refine ⟨⟨f,?_,?_⟩,fs,proj⟩
  · intro x y hxy
    exact funext fun i => hc i (by rw [← proj, ← proj, hxy])
  · refine Hom.range_eq_top.mp (top_unique (Ortho.le_of_map_le hp.sum_univ fun i => ?_))
    rw [Hom.map_top, ← hr]
    intro y hy
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    exact Hom.mem_range.mpr ⟨_,fs i x⟩

theorem exists_iso (h : Plan N a b p) :
    ∃ e : N.obj ≅ₒ Y, (∀ i, (Mural.mk N e).Presents i (a i) (b i)) ∧
      (Mural.mk N e).pin = p := by
  classical
  choose c hc hr hct using h.descend
  obtain ⟨e,es,pe⟩ := assemble h.diag c hc hr
  let n := Mural.mk N e
  have hs (i) (x) : n.slot i x = c i x := es i x
  refine ⟨e, fun i => ⟨fun t => ?_, h.dom i⟩, ?_⟩
  · obtain ⟨u,hu,he⟩ := hct i t
    exact ⟨u,hu,(hs i _).trans he⟩
  · funext i
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [pe]
    change n.slot i ((e.symm (e x)) i) = _
    rw [e.symm_apply_apply]
    exact hs i _

def build (h : Plan N a b p) : Mural ι X Y := ⟨N,h.exists_iso.choose⟩

theorem net_build (h : Plan N a b p) : h.build.net = N := rfl

theorem presents (h : Plan N a b p) (i) : h.build.Presents i (a i) (b i) :=
  h.exists_iso.choose_spec.1 i

theorem pin_build (h : Plan N a b p) : h.build.pin = p :=
  h.exists_iso.choose_spec.2

end Plan

end Mural
end OAI.NumberTheory.BSD
