module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Lens
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Lens calculus: cancellation and kernels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Arr
set_option linter.unusedSectionVars false

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D} [Pack.Family F L]
variable {Z : Type 1} [One Z] {S : Flavor F L Z}

namespace TrueImage

variable {f g : D.C.Arr}

theorem epi (e : f.Epi) : TrueImage D f := by
  rw [TrueImage, e.im]
  exact D.saturated_full _

theorem exact (h : Exact f g) (b : D.Bundle g.tgt) : TrueImage D f := by
  rw [TrueImage, h.mid, h.eq]
  exact b.saturated_ker ⟨rfl,rfl⟩

theorem plus (hf : TrueImage D f) (hg : TrueImage D g) : TrueImage D (f ⊞ g) := by
  rw [TrueImage, tgt_plus, im_plus]
  exact hf.box hg

theorem comp (hg : TrueImage D g) (m : g.Mono) (hf : TrueImage D f) (e : f.tgt = g.src) :
    TrueImage D (g ⊚ f) := by
  rwₒ [TrueImage, tgt_comp, im_comp]
  exact hf.map_of_mono ⟨e.symm,rfl⟩ m hg

theorem conj (hf : TrueImage D f) {i j} (h : Conj i j f g) : TrueImage D g := by
  rw [TrueImage, ← h.im]
  exact hf.map_of_iso (by wt) h.rightIso

end TrueImage

variable [S.Laws] {c d : ι → ℝ} {x y w t : Lens F L Z}
variable {A B C E : Z → D.C.Ob} {f g : Z → D.C.Arr}

namespace Lens.Fits.Has

variable {a : x.Fits S c A} {b : y.Fits S c B} {e : w.Fits S c C}

theorem tight (h : a.Has b f) (s : TrueImage D (f 1)) :
    x.pack.Tight y.pack (x.read y f 1) :=
  Flavor.Laws.tight a.valid b.valid (a.see_on b (h.on 1)) (h.read_graph 1)
    (s.conj (a.conj b (h.on 1)).symm)

theorem cancel_mono (hg : b.Has e g) (m : (g 1).Mono) (s : TrueImage D (g 1))
    (on : ∀ z, f z :ₒ A z ⟶ B z) (h : a.Has e (fun z => g z ⊚ f z)) : a.Has b f := by
  have ng := hg.tight s
  have mg : (y.read w g 1).Mono := D.η.mono_arrT ((b.conj e (hg.on 1)).mono_iff.mpr m)
  have p := a.read_on b (on 1)
  have eq (z) := a.read_comp b e (hg.on z) (on z)
  have gr := h.read_graph 1
  rw [eq 1] at gr
  refine ⟨on, _, ng.cancel_mono mg p gr, fun z => ?_⟩
  rw [← read]
  have k := h.read_eq z 1
  rw [eq z, eq 1, hg.read_eq z 1] at k
  exact mg.cancel (((a.read_on b (on z)).tgt.trans ng.on.src.symm)) (p.tgt.trans ng.on.src.symm) k

theorem cancel_epi (hf : a.Has b f) (m : (f 1).Epi)
    (on : ∀ z, g z :ₒ B z ⟶ C z) (h : a.Has e (fun z => g z ⊚ f z)) : b.Has e g := by
  have nf := hf.tight (.epi m)
  have ef : (x.read y f 1).Epi := D.η.epi_arrT ((a.conj b (hf.on 1)).epi_iff.mpr m)
  have p := b.read_on e (on 1)
  have eq (z) := a.read_comp b e (on z) (hf.on z)
  have gr := h.read_graph 1
  rw [eq 1] at gr
  refine ⟨on, _, nf.cancel_epi ef p gr, fun z => ?_⟩
  rw [← read]
  have k := h.read_eq z 1
  rw [eq z, eq 1, hf.read_eq z 1] at k
  have := b.read_on e (on z)
  have := nf.on
  exact ef.cancel (by wt) (by wt) k

theorem kernel (h : a.Has b f) (s : TrueImage D (f 1))
    (on : ∀ z, g z :ₒ C z ⟶ A z) (m : ∀ z, (g z).Mono)
    (ex : ∀ z, Exact (g z) (f z)) :
    ∃ w : Lens F L Z, ∃ k : w.Fits S c C, k.Has a g := by
  let u := (x.read y f 1).ker
  have wit : x.pack.Wit u := (h.tight s).ker
  have see z := a.see_on b (h.on z)
  have eta z : D.η.cut (x.see y f z).ker = u := by
    rw [D.η.cut_kerT, h.seen]
  have reg z : D.Reg (x.obj z) u :=
    (a.bundle_obj z).reg_of_eq (by rw [← (see z).src]; exact ker_le_full _) (eta z)
  have align (z : Z) : ∃ i, (i :ₒ D.pre (x.obj z) u ⟶ C z) ∧ i.Iso ∧
      x.i z ⊚ D.inc (x.obj z) u = g z ⊚ i := by
    have eq := ((b.bundle_obj z).saturated_ker (see z)).sat_eq (eta z)
    have ha := a.on z
    have hg := on z
    have ker : (x.i z ⊚ D.inc (x.obj z) u).im = (g z).im := by
      rwₒ [im_comp, (reg z).im_inc, eq, (a.conj b (h.on z)).ker, (ex z).eq]
    have hm := (a.iso z).mono.comp (D.mono_inc (x.obj z) u) (by wt)
    exact ⟨_, by wt, iso_into hm (m z) (by wt) ker,
      (comp_into (m z) (by wt) ker.le).symm⟩
  choose i hi iso sq using align
  refine ⟨⟨x.pack.pre u, _, i⟩, ⟨Flavor.Laws.pre a.valid wit (reg 1), hi, iso⟩,
    shows _ _ on wit.incl.toGraph fun z => ?_⟩
  refine ⟨_, D.inc_on (x.obj z) u, sq z, ?_⟩
  rw [(reg z).eta_inc, a.base]

theorem cokernel (h : a.Has b f) (s : ∀ z, TrueImage D (f z))
    (on : ∀ z, g z :ₒ B z ⟶ C z) (epi : ∀ z, (g z).Epi)
    (ex : ∀ z, Exact (f z) (g z)) :
    ∃ w : Lens F L Z, ∃ k : w.Fits S c C, b.Has k g := by
  let u := (x.read y f 1).im
  have wit : y.pack.Wit u := (h.tight (s 1)).im
  have see z := a.see_on b (h.on z)
  have eta z : D.η.cut (x.see y f z).im = u := by
    rw [D.η.cut_imT, h.seen]
  have reg z : D.Reg (y.obj z) u :=
    (b.bundle_obj z).reg_of_eq (by rw [← (see z).tgt]; exact im_le_full _) (eta z)
  have align (z : Z) : ∃ i, (i :ₒ D.post (y.obj z) u ⟶ C z) ∧ i.Iso ∧
      i ⊚ D.proj (y.obj z) u = g z ⊚ y.i z := by
    have con := a.conj b (h.on z)
    have eq := ((s z).conj con.symm).sat_eq (eta z)
    rw [(see z).tgt] at eq
    have hb := b.on z
    have hg := on z
    have im : (g z ⊚ y.i z).ker = (D.proj (y.obj z) u).ker := by
      rwₒ [ker_comp, (reg z).ker_proj, eq, ← (ex z).eq, ← con.im, (b.iso z).mono.comap_map]
    have eg := (epi z).comp (b.iso z).epi (by wt)
    exact ⟨_, by wt, iso_outOf eg (D.epi_proj ..) (by wt) im,
      outOf_comp (D.epi_proj ..) (by wt) im.ge⟩
  choose i hi iso sq using align
  refine ⟨⟨y.pack.post u, _, i⟩, ⟨Flavor.Laws.post b.valid wit (reg 1), hi, iso⟩,
    shows _ _ on wit.proj.toGraph fun z => ?_⟩
  refine ⟨_, D.proj_on (y.obj z) u, sq z, ?_⟩
  rw [(reg z).eta_proj, b.base]

/-- Transfer witness across a commutative square with witnessed vertical arrows,
left one epic. -/
theorem transfer (hf : a.Has b f) {e' : t.Fits S c E} {p q}
    (hp : a.Has e p) (hq : b.Has e' q) (ep : (p 1).Epi)
    (on : ∀ z, g z :ₒ C z ⟶ E z) (sq : ∀ z, q z ⊚ f z = g z ⊚ p z) :
    e.Has e' g :=
  hp.cancel_epi ep on ((hq.comp hf).congr sq)

end Lens.Fits.Has
end OAI.NumberTheory.BSD.RADCOM.Diag
