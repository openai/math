module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Kernel lemma for finite-support widths

We package the strict line-invariance condition needed by
`Cuts.decompose_via`, in `Supported`. Gives decomposition
for standard widths and variants translated in finitely many axes.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Kernel
open AG AG.Space CategoryTheory AG.Kernel

variable {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
variable {ι J : Type} {c : ι → Color} {I : OptI A}
variable {s : Finset ι}
variable {L M N : Line (E.powX A c)} {W V T : HMat ι}

/-- Line of given width, supported strictly on axes s. -/
structure Supported (I : OptI A) (s : Finset ι) (L : Line (E.powX A c)) (W : HMat ι) : Prop where
  has : E.HasWidth I c L W
  mask : L.pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) = L

namespace Supported

theorem sub (h : Supported I s L W) (g : Supported I s M V) :
    Supported I s (L - M) (W - V) where
  has := h.has.sub g.has
  mask := by rw [Line.pull_sub, h.mask, g.mask]

theorem sum {s' : Finset J} {L : J → Line (E.powX A c)} {W : J → HMat ι}
    (h : ∀ j ∈ s', Supported I s (L j) (W j)) :
    Supported I s (∑ j ∈ s', L j) (∑ j ∈ s', W j) where
  has := HasWidth.sum fun j hj => (h j hj).has
  mask := by
    rw [Line.pull_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).mask

theorem width_mask (I : OptI A) (h : W.On s) :
    (E.width I c W).pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) =
      E.width I c W := by
  rw [Line.pull_comp, E.pull_width_pad I c _ Subtype.val_injective]
  exact E.width_restr_of_on I c h

theorem standard [CubeLaw] (h : W.Standard I.isSome c) (hs : W.On s) :
    Supported I s (E.width I c W) W where
  has := E.hasWidth I h
  mask := width_mask I hs

private theorem fixes :
    Fixes (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) := by
  intro L h x hx
  rw [← h, Line.pull_comp] at hx
  exact E.axes_sect c Subtype.val_injective hx

theorem padHas (h : Supported I s L W) :
    E.HasWidth I (c ∘ (Subtype.val : s → ι))
      (L.pull (E.pad A c Subtype.val)) (W.restr s) := by
  rw [← E.lin_select_adj I c Subtype.val_injective, W.restr_eq, ← HMat.pull_adj]
  exact h.has.pull (.adj (.select fun _ => rfl))

variable [RR] [DivLES]

theorem bpf (hN : Supported I s N T) (hL : Supported I s L W) (hM : Supported I s M V)
    (hpos : (T-W-V).PosDefOn s)
    {u v x : (E.powX A c).Fn} (hu : u ∈ L.sects) (hv : v ∈ M.sects)
    (hb : Bpf u v) (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = u*a + v*b := by
  have := RR.projective E A (c ∘ (Subtype.val : s → ι))
  exact bpf_via _ _ fixes hL.mask hM.mask hN.mask
    (((hN.sub hL).sub hM).padHas.acyclic hpos.restr) hu hv hb hx

/-- Kernel lemma at finite support: successive Cartier walls, PSD
decrements, PD range through total decrement. -/
theorem cuts (hN : Supported I s N T)
    {L : J → Line (E.powX A c)} {W : J → HMat ι} {u : J → (E.powX A c).Fn}
    {S : Finset J} {p : J → ℕ}
    (hL : ∀ j ∈ S, Supported I s (L j) (W j))
    (hpos : (T - ∑ j ∈ S, W j).PosDefOn s)
    (hn : ∀ j ∈ S, 0 ≤ W j)
    (hc : Cuts u S p)
    (hu : ∀ j ∈ S, u j ∈ (L j).sects)
    {x : (E.powX A c).Fn} (hx : x ∈ N.sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), (∀ j ∈ S, u j P = 0) → x P = 0) :
    ∃ z : J → (E.powX A c).Fn, (∀ j ∈ S, z j ∈ (N - L j).sects) ∧ x = ∑ j ∈ S, u j * z j := by
  have := RR.projective E A (c ∘ (Subtype.val : s → ι))
  refine hc.decompose_via _ _ (E.pad_axes A c Subtype.val_injective)
    fixes hN.mask (fun j hj => (hL j hj).mask) hu ?_ hx hz
  intro t ht
  have hpt : (T - ∑ j ∈ t, W j).PosDefOn s := hpos.of_le (sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg ht fun j hj _ => hn j hj) T)
  exact (hN.sub (sum (fun j hj => hL j (ht hj)))).padHas.acyclic hpt.restr

/-- Single Cartier division, without positivity or even numerical
width condition. Here only the mask condition is used. -/
theorem divide_mask
    (hN : N.pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) = N)
    (hL : L.pull (E.axes A c (Subtype.val : s → ι) ≫ E.pad A c Subtype.val) = L)
    {u x : (E.powX A c).Fn} (hu : u ∈ L.sects) (hc : (E.powX A c).Cartier u)
    (hx : x ∈ N.sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), u P = 0 → x P = 0) :
    ∃ a ∈ (N-L).sects, x = u * a := by
  have := RR.projective E A (c ∘ (Subtype.val : s → ι))
  let f := E.pad A c (Subtype.val : s → ι)
  let g := E.axes A c (Subtype.val : s → ι)
  have he : f ≫ g = 𝟙 _ := E.pad_axes A c Subtype.val_injective
  have eu : g.comap (f.comap u) = u := fixes hL hu
  have ex : g.comap (f.comap x) = x := fixes hN hx
  have hc' : (E.powX A _).Cartier (f.comap u) := by
    intro R P
    obtain ⟨S,Q,k,hk,e,hQ⟩ := hc (f P)
    refine ⟨S, g Q, k, hk, ?_, ?_⟩
    · rw [← Hom.natural_one, e, ← comp_apply, he, id_apply]
    · change IsRegular (g.comap (f.comap u) Q)
      rwa [eu]
  obtain ⟨a,ha,e⟩ := DivLES.div (L.comap_mem f hu) hc' (N.comap_mem f hx) (by
    ext R P; exact hz _ P.property)
  refine ⟨g.comap a, ?_, by rw [← ex, e, map_mul, eu]⟩
  rw [← hN, ← hL]
  exact Line.comap_mem (N.pull f - L.pull f) g ha

end Supported

/-! ## Specialization to standard widths -/

variable [CubeLaw] [RR] [DivLES]

theorem cuts_width (hT : T.Standard I.isSome c) (hs : T.On s)
    {W : J → HMat ι} {u : J → (E.powX A c).Fn} {S : Finset J} {p : J → ℕ}
    (hw : ∀ j ∈ S, (W j).Standard I.isSome c) (hws : ∀ j ∈ S, (W j).On s)
    (hpos : (T - ∑ j ∈ S, W j).PosDefOn s)
    (hn : ∀ j ∈ S, 0 ≤ W j)
    (hc : Cuts u S p)
    (hu : ∀ j ∈ S, u j ∈ (E.width I c (W j)).sects)
    {x} (hx : x ∈ (E.width I c T).sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), (∀ j ∈ S, u j P = 0) → x P = 0) :
    ∃ z : J → (E.powX A c).Fn, (∀ j ∈ S, z j ∈ (E.width I c (T - W j)).sects) ∧
      x = ∑ j ∈ S, u j * z j := by
  obtain ⟨z,hz,e⟩ := Supported.cuts (.standard hT hs)
    (fun j hj => .standard (hw j hj) (hws j hj)) hpos hn hc hu hx hz
  refine ⟨z, fun j hj => ?_, e⟩
  rw [E.width_sub I (hw j hj)]
  exact hz j hj

omit [CubeLaw] in
theorem divide_width (hw : W.Standard I.isSome c)
    {u x} (hu : u ∈ (E.width I c W).sects) (hc : (E.powX A c).Cartier u)
    (hx : x ∈ (E.width I c T).sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), u P = 0 → x P = 0) :
    ∃ a ∈ (E.width I c (T-W)).sects, x = u * a := by
  classical
  obtain ⟨s,hs⟩ := T.exists_on
  obtain ⟨t,ht⟩ := W.exists_on
  rw [E.width_sub I hw]
  exact Supported.divide_mask (s := s ∪ t)
    (Supported.width_mask I (hs.mono Finset.subset_union_left))
    (Supported.width_mask I (ht.mono Finset.subset_union_right)) hu hc hx hz

/-! ## Two-wall case -/

def pair {α : Type*} (a b : α) (p : Bool) : α := if p then b else a

/-- Two successive cuts. -/
def Two {X : Space A} (u v : X.Fn) : Prop := Cuts (pair u v) Finset.univ (pair 0 1)

omit [CubeLaw] [RR] [DivLES] in
theorem Two.intro {X : Space A} {u v : X.Fn}
    (hu : CanCut (pair u v) ∅ false) (hv : CanCut (pair u v) {false} true) : Two u v := by
  intro i _ t _ hit hp he
  cases i
  · have : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      rintro (_|_)
      · exact hit
      exact fun h => Nat.not_succ_le_zero _ (hp _ h))
    rwa [this]
  · have hf : false ∈ t := he false (Finset.mem_univ _) (by decide)
    have : t = {false} := Finset.ext (by rintro (_|_) <;> simp [hf,hit])
    rwa [this]

theorem Two.width {u v : (E.powX A c).Fn} (hc : Two u v)
    (hT : T.Standard I.isSome c) (hs : T.On s)
    (hw : W.Standard I.isSome c) (hws : W.On s)
    (hv : V.Standard I.isSome c) (hvs : V.On s)
    (hpos : (T - W - V).PosDefOn s)
    (hn : 0 ≤ W) (hn' : 0 ≤ V)
    (hu : u ∈ (E.width I c W).sects)
    (hu' : v ∈ (E.width I c V).sects)
    {x} (hx : x ∈ (E.width I c T).sects)
    (hz : ∀ ⦃R⦄ (P : E.powX A c R), u P = 0 → v P = 0 → x P = 0) :
    ∃ a ∈ (E.width I c (T-W)).sects, ∃ b ∈ (E.width I c (T-V)).sects,
      x = u*a + v*b := by
  simp only [Two] at hc
  have hpos' : (T - ∑ i, pair W V i).PosDefOn s := by
    rw [Fintype.sum_bool, add_comm, ← sub_sub]
    exact hpos
  obtain ⟨z,hz',e⟩ := cuts_width hT hs
    (by rintro (_|_) _; exact hw; exact hv)
    (by rintro (_|_) _; exact hws; exact hvs)
    hpos'
    (by rintro (_|_) _; exact hn; exact hn')
    hc (by rintro (_|_) _; exact hu; exact hu')
    hx (fun _ P h => hz P (h false (Finset.mem_univ _)) (h true (Finset.mem_univ _)))
  rw [Fintype.sum_bool, add_comm] at e
  exact ⟨_,hz' false (Finset.mem_univ _), _,hz' true (Finset.mem_univ _), e⟩

end OAI.NumberTheory.BSD.RADCOM.Curve.Kernel
