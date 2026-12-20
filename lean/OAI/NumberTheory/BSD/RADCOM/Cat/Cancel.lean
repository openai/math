module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-! Mono/epi/iso and exactness API. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Cut

theorem mono_iff :
    f.Mono ↔ ∀ ⦃x : C.El⦄, x ∈ f.src.full → f x = 0 → x = 0 :=
  ⟨fun h _ hx e => mem_bot.mp (mem_of_le (le_of_eq h) (mem_ker.mpr ⟨hx,e⟩)),
   fun h => bot_unique fun _ hx => mem_bot.mpr (h hx.1 hx.2)⟩

theorem Mono.inj (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full)
    (e : f x = f y) : x = y :=
  sub_eq_zero.mp <| mono_iff.mp m (Cut.sub_mem _ hx hy) (by rw [map_sub,e,sub_self])

theorem Mono.inj_iff (m : f.Mono) (hx : x ∈ f.src.full) (hy : y ∈ f.src.full) :
    f x = f y ↔ x = y :=
  ⟨m.inj hx hy, congrArg f.run⟩

theorem Mono.ker (m : f.Mono) : f.ker = ⊥ := m

theorem epi_iff :
    f.Epi ↔ ∀ ⦃y : C.El⦄, y ∈ f.tgt.full → ∃ x ∈ f.src.full, f x = y :=
  ⟨fun e _ hy => mem_im.mp (mem_of_le (ge_of_eq e) hy),
   fun h => le_antisymm f.im_le_full (fun _ hy => mem_im.mpr (h hy))⟩

theorem Epi.surj (e : f.Epi) (hy : y ∈ f.tgt.full) : ∃ x ∈ f.src.full, f x = y :=
  epi_iff.mp e hy

theorem Epi.im (e : f.Epi) : f.im = f.tgt.full := e

theorem Iso.mono (i : f.Iso) : f.Mono := i.1
theorem Iso.epi (i : f.Iso) : f.Epi := i.2

theorem Mono.cancel (m : h.Mono)
    (mf : f.tgt = h.src) (mg : g.tgt = h.src)
    (e : h ⊚ f = h ⊚ g) : f = g :=
  ext (by simpa only [src_comp] using congrArg Arr.src e) (mf.trans mg.symm)
    (fun x => m.inj (mf ▸ f.apply_mem x) (mg ▸ g.apply_mem x) (congr_apply e x))

theorem Epi.cancel (epi : h.Epi)
    (mf : h.tgt = f.src) (mg : h.tgt = g.src)
    (e : f ⊚ h = g ⊚ h) : f = g := by
  apply ext_mem ⟨mf.symm.trans mg, by simpa only [tgt_comp] using congrArg Arr.tgt e⟩
  rw [← mf]
  intro y hy; obtain ⟨x,_,rfl⟩ := epi.surj hy
  exact congr_apply e x

theorem Mono.cancel_iff (m : h.Mono) (mf : f.tgt = h.src) (mg : g.tgt = h.src) :
    h ⊚ f = h ⊚ g ↔ f = g := ⟨m.cancel mf mg, by rintro rfl; rfl⟩

theorem Epi.cancel_iff (epi : h.Epi) (mf : h.tgt = f.src) (mg : h.tgt = g.src) :
    f ⊚ h = g ⊚ h ↔ f = g := ⟨epi.cancel mf mg, by rintro rfl; rfl⟩

theorem ker_le_ker_comp (g f : C.Arr) : f.ker ≤ (g ⊚ f).ker := by
  intro x hx
  obtain ⟨hx,e⟩ := mem_ker.mp hx
  exact mem_ker.mpr ⟨hx, by simp [e]⟩

theorem im_comp_le_im (g f : C.Arr) : (g ⊚ f).im ≤ g.im := by
  rw [im_comp]; exact map_le_im ..

theorem Mono.of_comp (m : (g ⊚ f).Mono) : f.Mono :=
  bot_unique ((ker_le_ker_comp g f).trans m.ker.le)

theorem Epi.of_comp (e : (g ⊚ f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (e.im.ge.trans (im_comp_le_im g f))

theorem Mono.ker_comp (m : g.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).ker = f.ker := by
  rw [Arr.ker_comp mid,m.ker,comap_bot]

theorem Epi.im_comp (e : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).im = g.im := by
  rw [Arr.im_comp,e.im,mid,map_full rfl]

theorem Mono.comp (mg : g.Mono) (mf : f.Mono) (mid : f.tgt = g.src) :
    (g ⊚ f).Mono := (mg.ker_comp mid).trans mf

theorem Epi.comp (eg : g.Epi) (ef : f.Epi) (mid : f.tgt = g.src) :
    (g ⊚ f).Epi := (ef.im_comp mid).trans eg

theorem Iso.comp (ig : g.Iso) (i : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Iso :=
  ⟨ig.mono.comp i.mono mid,ig.epi.comp i.epi mid⟩

theorem Mono.comap_map (m : f.Mono) (h : U ≤ f.src.full) :
    f.comap (f.map U) = U := comap_map_of_le (m.ker.le.trans bot_le) h

theorem Epi.map_comap (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.map (f.comap U) = U := map_comap_of_le (h.trans e.im.ge)

theorem Mono.map_le_map_iff (m : f.Mono) (h : U ≤ f.src.full) :
    f.map U ≤ f.map V ↔ U ≤ V := by
  rw [map_le_iff_le_comap h, Arr.comap_map, m.ker, bot_sup_eq, le_inf_iff, and_iff_left h]

theorem Epi.comap_le_comap_iff (e : f.Epi) (h : U ≤ f.tgt.full) :
    f.comap U ≤ f.comap V ↔ U ≤ V := by
  rw [← map_le_iff_le_comap (comap_le_full ..), e.map_comap h]

theorem Mono.map_inj (m : f.Mono) (hu : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    f.map U = f.map V ↔ U = V := by
  rw [le_antisymm_iff, m.map_le_map_iff hu, m.map_le_map_iff hv, ← le_antisymm_iff]

theorem Epi.comap_inj (e : f.Epi) (hu : U ≤ f.tgt.full) (hv : V ≤ f.tgt.full) :
    f.comap U = f.comap V ↔ U = V := by
  rw [le_antisymm_iff,e.comap_le_comap_iff hu,e.comap_le_comap_iff hv,← le_antisymm_iff]

theorem Mono.map_inf (m : f.Mono) (U V : C.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V :=
  Arr.map_inf (m.ker.le.trans bot_le) U

theorem Epi.comap_sup (e : f.Epi) (U V : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ⊔ f.comap V := by
  rw [← comap_inf_tgt, sup_inf_full_distrib,
      Arr.comap_sup (by rw [e.im]; exact inf_le_right), comap_inf_tgt, comap_inf_tgt]

theorem Mono.apply_mem_map_iff (m : f.Mono) (hx : x ∈ f.src.full) :
    f x ∈ f.map U ↔ x ∈ U := by
  have hc := (mem_comap (x := x) (f := f) (U := f.map U))
  rw [Arr.comap_map, m.ker, bot_sup_eq, mem_inf, and_iff_left hx, and_iff_right hx] at hc
  exact hc.symm

end Arr

namespace Ob

@[simp] theorem mono_id (X : C.Ob) : X.id.Mono := ker_id X
@[simp] theorem epi_id (X : C.Ob) : X.id.Epi := im_id X
@[simp] theorem iso_id (X : C.Ob) : X.id.Iso := ⟨X.mono_id,X.epi_id⟩

end Ob

namespace Arr

theorem mono_of_left_inv (e : g ⊚ f = f.src.id) : f.Mono :=
  Mono.of_comp (g := g) (by rw [e]; exact Ob.mono_id _)

theorem epi_of_right_inv (e : f ⊚ g = f.tgt.id) : f.Epi :=
  Epi.of_comp (f := g) (by rw [e]; exact Ob.epi_id _)

end Arr

namespace Exact
open Arr

theorem comp (p : Exact f g) : g ⊚ f = f.src.zero g.tgt :=
  (comp_eq_zero_iff p.mid).mpr p.eq.le

theorem apply_apply (p : Exact f g) (x : C.El) : g (f x) = 0 :=
  congr_apply p.comp x

theorem lift (p : Exact f g) (hy : y ∈ g.src.full) (h : g y = 0) :
    ∃ x ∈ f.src.full, f x = y :=
  mem_im.mp (p.eq.symm ▸ mem_ker.mpr ⟨hy,h⟩)

theorem of_el (mid : f.tgt = g.src)
    (zero : ∀ x ∈ f.src.full, g (f x) = 0)
    (lift : ∀ y ∈ g.src.full, g y = 0 → ∃ x ∈ f.src.full, f x = y) :
    Exact f g := by
  refine ⟨mid, Cut.ext fun y => ?_⟩
  rw [mem_im,mem_ker]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨mid ▸ f.apply_mem _, zero _ hx⟩,
         fun h => lift _ h.1 h.2⟩

theorem pre (p : Exact f g) (epi : h.Epi) (mid : h.tgt = f.src) : Exact (f ⊚ h) g :=
  ⟨p.mid, (epi.im_comp mid).trans p.eq⟩

theorem post (p : Exact f g) (mono : h.Mono) (mid : g.tgt = h.src) : Exact f (h ⊚ g) :=
  ⟨p.mid, p.eq.trans (mono.ker_comp mid).symm⟩

end Exact
end OAI.NumberTheory.BSD.RADCOM.Sheet
