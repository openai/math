module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Saturation of rational cuts

We allow non-bundle ambient for Saturated, and show existence of
saturation there too; e.g., sat A ⊥ is the torsion subobject of A.
The main API (`Reg`) concerns bundle ambient.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

/-! ## The saturation criterion -/

theorem Saturated.le_iff {W : Coh} {A U V} (h : W.Saturated A U) (v : V ≤ A.full) :
    V ≤ U ↔ W.η.cut V ≤ W.η.cut U := by
  refine ⟨fun k => W.η.cut_mono k, fun e => ?_⟩
  rw [← Ob.ker_proj h.le]
  apply h.bundle.le_ker (by wt) (by wt)
  rwa [← W.η.cut_kerT, Ob.ker_proj h.le]

theorem saturated_of_le (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, V ≤ A.full → W.η.cut V ≤ W.η.cut U → V ≤ U) : W.Saturated A U := by
  refine ⟨u,(W.bundle_iff _).mpr ?_⟩
  intro V v e
  rw [← (A.epi_proj U).map_comap (show V ≤ (A.proj U).tgt.full by wt)]
  rwₒ [Arr.map_eq_bot_iff, Ob.ker_proj u]
  apply h (by wt)
  rwₒ [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]

theorem saturated_of_max (u : U ≤ A.full)
    (h : ∀ ⦃V⦄, U ≤ V → V ≤ A.full → W.η.cut V = W.η.cut U → V ≤ U) :
    W.Saturated A U := by
  apply W.saturated_of_le u
  intro V v e
  apply le_trans le_sup_right
  apply h le_sup_left (sup_le u v)
  rw [W.η.cut_sup, sup_eq_left.mpr e]

theorem saturated_bot : W.Saturated A ⊥ ↔ W.Bundle A := by
  constructor
  · exact fun h => h.bundle.of_mono (A.proj_on ⊥) A.iso_proj_bot.mono
  · exact fun h => ⟨bot_le, h.of_iso (A.proj_on ⊥) A.iso_proj_bot⟩

@[wt] theorem Bundle.saturated_bot {W : Coh} {A} (h : W.Bundle A) : W.Saturated A ⊥ :=
  W.saturated_bot.mpr h

@[wt] theorem saturated_full (A) : W.Saturated A A.full :=
  W.saturated_of_le le_rfl (fun _ h _ => h)

namespace Saturated
variable {W}

theorem eq_of_eta (h : W.Saturated A U) (k : W.Saturated A V)
    (e : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((k.le_iff h.le).mpr e.le) ((h.le_iff k.le).mpr e.ge)

theorem eta_inj (h : W.Saturated A U) (k : W.Saturated A V) :
    W.η.cut U = W.η.cut V ↔ U = V :=
  ⟨h.eq_of_eta k, congrArg _⟩

theorem map_le_iff (h : W.Saturated B V) (hf : f :ₒ A ⟶ B) (u : U ≤ A.full) :
    f.map U ≤ V ↔ (W.η.arr f).map (W.η.cut U) ≤ W.η.cut V := by
  rwₒ [h.le_iff, W.η.cut_mapT]

theorem comap (h : W.Saturated B V) (hf : f :ₒ A ⟶ B) : W.Saturated A (f.comap V) := by
  have v := h.le
  apply W.saturated_of_le (by wt)
  intro U u e
  rwₒ [← Arr.map_le_iff_le_comap, h.map_le_iff hf u, Arr.map_le_iff_le_comap]
  rwa [← W.η.cut_comapT (by wt)]

@[wt] theorem inf (h : W.Saturated A U) (k : W.Saturated A V) : W.Saturated A (U ⊓ V) := by
  apply W.saturated_of_le (inf_le_left.trans h.le)
  intro Z z e
  rwa [W.η.cut_infT h.le k.le, le_inf_iff, ← h.le_iff z, ← k.le_iff z, ← le_inf_iff] at e

theorem map (h : W.Saturated A U) (hf : f :ₒ A ⟶ B)
    (k : W.Saturated B f.im) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  have u := h.le
  apply W.saturated_of_le (by wt)
  intro V v e
  have le := (k.le_iff v).mpr (e.trans (W.η.cut_mono (f.map_le_im U)))
  rw [← Arr.map_comap_of_le le]
  apply f.map_mono
  rwₒ [h.le_iff, W.η.cut_comapT]
  apply ((W.η.arr f).comap_mono e).trans
  rwₒ [← W.η.cut_comapT, Arr.comap_map_of_le l]

/-- For an epi, saturation pushes down as long as the image
is formed on a subobject above the kernel. -/
theorem map_of_epi (h : W.Saturated A U) (hf : f :ₒ A ⟶ B)
    (e : f.Epi) (l : f.ker ≤ U) : W.Saturated B (f.map U) := by
  exact h.map hf (by rw [e.im,hf.tgt]; exact W.saturated_full B) l

theorem map_of_mono (h : W.Saturated A U) (hf : f :ₒ A ⟶ B)
    (m : f.Mono) (k : W.Saturated B f.im) : W.Saturated B (f.map U) :=
  h.map hf k (by rw [m.ker]; exact bot_le)

theorem map_of_iso (h : W.Saturated A U) (hf : f :ₒ A ⟶ B)
    (i : f.Iso) : W.Saturated B (f.map U) :=
  h.map_of_epi hf i.epi (by rw [i.mono.ker]; exact bot_le)

end Saturated

theorem Bundle.saturated_ker {W : Coh} {A B} {f : W.C.Arr} (h : W.Bundle B)
    (hf : f :ₒ A ⟶ B) : W.Saturated A f.ker :=
  h.saturated_bot.comap hf

/-- Saturated kernel is equivalent to bundle target, for an epi. -/
theorem saturated_ker (hf : f :ₒ A ⟶ B) (e : f.Epi) :
    W.Saturated A f.ker ↔ W.Bundle B := by
  refine ⟨fun h => ?_, fun k => k.saturated_ker hf⟩
  have := h.map_of_epi hf e le_rfl
  rwa [Arr.map_ker, W.saturated_bot] at this

/-! ## Existence of saturation -/

theorem exists_saturated (u : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T,t,e,b⟩ := W.exists_torsion (A.quot U)
  have h : W.Saturated (A.quot U) T := ⟨t,b⟩
  refine ⟨_, h.comap (A.proj_on U), ?_⟩
  rwₒ [W.η.cut_comapT, e, Arr.comap_bot, ← W.η.cut_kerT, Ob.ker_proj u]

theorem sat_of_cut (u : U ≤ A.full) :
    W.Saturated A (W.sat A (W.η.cut U)) ∧ W.η.cut (W.sat A (W.η.cut U)) = W.η.cut U :=
  Classical.epsilon_spec (W.exists_saturated u)

theorem Saturated.sat_eq {W : Coh} {A U X} (h : W.Saturated A U)
    (e : W.η.cut U = X) : W.sat A X = U := by
  subst X
  obtain ⟨k,l⟩ := W.sat_of_cut h.le
  exact k.eq_of_eta h l

theorem le_sat (u : U ≤ A.full) : U ≤ W.sat A (W.η.cut U) := by
  obtain ⟨h,e⟩ := W.sat_of_cut u
  exact (h.le_iff u).mpr e.ge

theorem sat_full (A) : W.sat A (W.η.ob A).full = A.full :=
  (W.saturated_full A).sat_eq (W.η.cut_fullT A)

theorem saturated_sat_bot (A) : W.Saturated A (W.sat A ⊥) := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).1

@[simp] theorem eta_sat_bot (A) : W.η.cut (W.sat A ⊥) = ⊥ := by
  rw [← W.η.cut_bot]; exact (W.sat_of_cut bot_le).2

theorem le_sat_bot_iff (u : U ≤ A.full) : U ≤ W.sat A ⊥ ↔ W.η.cut U = ⊥ := by
  rw [(W.saturated_sat_bot _).le_iff u, eta_sat_bot, le_bot_iff]

theorem tor_pre_bot (A) : W.Tor (W.pre A ⊥) :=
  (W.tor_sub (W.saturated_sat_bot A).le).mpr (W.eta_sat_bot A)

theorem tor_iff_sat_bot : W.Tor A ↔ W.sat A ⊥ = A.full := by
  rw [← (W.saturated_sat_bot A).le.ge_iff_eq, le_sat_bot_iff _ le_rfl, W.η.cut_fullT, tor_iff]

theorem Bundle.sat_bot {W : Coh} {A} (h : W.Bundle A) : W.sat A ⊥ = ⊥ :=
  h.saturated_bot.sat_eq W.η.cut_bot

theorem bundle_iff_sat_bot : W.Bundle A ↔ W.sat A ⊥ = ⊥ :=
  ⟨Bundle.sat_bot, fun e => W.saturated_bot.mp (e ▸ W.saturated_sat_bot A)⟩

/-! ## Rational cuts -/

namespace Bundle
variable {W}

theorem reg (h : W.Bundle A) (u : U ≤ A.full) : W.Reg A (W.η.cut U) :=
  ⟨⟨h, W.η.cut_le_fullT u⟩, U, u, rfl⟩

theorem reg_of_eq (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = X) :
    W.Reg A X := e ▸ h.reg u

@[wt] theorem reg_bot (h : W.Bundle A) : W.Reg A ⊥ := h.reg_of_eq bot_le W.η.cut_bot

@[wt] theorem reg_full (h : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  h.reg_of_eq le_rfl (W.η.cut_fullT A)

theorem reg_im (h : W.Bundle B) (t : f.tgt = B) : W.Reg B (W.η.arr f).im :=
  h.reg_of_eq (by wt) (W.η.cut_imT f)

theorem reg_ker (h : W.Bundle A) (s : f.src = A) : W.Reg A (W.η.arr f).ker :=
  h.reg_of_eq (by wt) (W.η.cut_kerT f)

end Bundle

namespace Reg
variable {W}

@[wt] theorem saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).1

theorem eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := by
  obtain ⟨_,u,rfl⟩ := h.lift; exact (W.sat_of_cut u).2

@[wt] theorem sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := h.saturated.le

theorem le_sat_iff (h : W.Reg A X) (u : U ≤ A.full) :
    U ≤ W.sat A X ↔ W.η.cut U ≤ X := by
  rw [h.saturated.le_iff u, h.eta_sat]

theorem le_sat (h : W.Reg A X) (u : U ≤ A.full) (l : W.η.cut U ≤ X) :
    U ≤ W.sat A X := (h.le_sat_iff u).mpr l

theorem sat_le_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X ≤ W.sat A Y ↔ X ≤ Y := by
  rw [k.le_sat_iff h.sat_le, h.eta_sat]

theorem sat_mono (h : W.Reg A X) (k : W.Reg A Y) (le : X ≤ Y) :
    W.sat A X ≤ W.sat A Y := (h.sat_le_sat k).mpr le

theorem sat_inj (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A X = W.sat A Y ↔ X = Y := by
  rw [le_antisymm_iff, h.sat_le_sat k, k.sat_le_sat h, ← le_antisymm_iff]

theorem eta_inf_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊓ W.sat A Y) = X ⊓ Y := by
  rw [W.η.cut_infT h.sat_le k.sat_le, h.eta_sat, k.eta_sat]

@[wt] theorem inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  h.bundle.reg_of_eq (by wt) (h.eta_inf_sat k)

theorem sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y :=
  (h.saturated.inf k.saturated).sat_eq (h.eta_inf_sat k)

theorem eta_sup_sat (h : W.Reg A X) (k : W.Reg A Y) :
    W.η.cut (W.sat A X ⊔ W.sat A Y) = X ⊔ Y := by
  rw [W.η.cut_sup, h.eta_sat, k.eta_sat]

@[wt] theorem sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  h.bundle.reg_of_eq (by wt) (h.eta_sup_sat k)

theorem eta_map_sat (h : W.Reg A X) (s : f.src = A) :
    W.η.cut (f.map (W.sat A X)) = (W.η.arr f).map X := by
  rwₒ [W.η.cut_mapT, h.eta_sat]

theorem map (h : W.Reg A X) (b : W.Bundle B) (hf : f :ₒ A ⟶ B) :
    W.Reg B ((W.η.arr f).map X) :=
  b.reg_of_eq (by wt) (h.eta_map_sat hf.src)

theorem eta_comap_sat (k : W.Reg B Y) (t : f.tgt = B) :
    W.η.cut (f.comap (W.sat B Y)) = (W.η.arr f).comap Y := by
  rwₒ [W.η.cut_comapT, k.eta_sat]

theorem comap (k : W.Reg B Y) (a : W.Bundle A) (hf : f :ₒ A ⟶ B) :
    W.Reg A ((W.η.arr f).comap Y) :=
  a.reg_of_eq (by wt) (k.eta_comap_sat hf.tgt)

theorem sat_comap (k : W.Reg B Y) (hf : f :ₒ A ⟶ B) :
    W.sat A ((W.η.arr f).comap Y) = f.comap (W.sat B Y) :=
  (k.saturated.comap hf).sat_eq (k.eta_comap_sat hf.tgt)

theorem map_sat_le_iff (h : W.Reg A X) (k : W.Reg B Y) (hf : f :ₒ A ⟶ B) :
    f.map (W.sat A X) ≤ W.sat B Y ↔ (W.η.arr f).map X ≤ Y := by
  rwₒ [k.le_sat_iff, h.eta_map_sat]

theorem map_sat_le (h : W.Reg A X) (k : W.Reg B Y) (hf : f :ₒ A ⟶ B)
    (l : (W.η.arr f).map X ≤ Y) :
    f.map (W.sat A X) ≤ W.sat B Y := (h.map_sat_le_iff k hf).mpr l

theorem sat_map_of_mono (h : W.Reg A X) (hf : f :ₒ A ⟶ B)
    (m : f.Mono) (k : W.Saturated B f.im) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_mono hf m k).sat_eq (h.eta_map_sat hf.src)

theorem sat_map_of_iso (h : W.Reg A X) (hf : f :ₒ A ⟶ B) (i : f.Iso) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_iso hf i).sat_eq (h.eta_map_sat hf.src)

theorem ker_le_sat_iff (h : W.Reg A X) (s : f.src = A) :
    f.ker ≤ W.sat A X ↔ (W.η.arr f).ker ≤ X := by
  rwₒ [h.le_sat_iff, W.η.cut_kerT]

theorem sat_map_of_epi (h : W.Reg A X) (hf : f :ₒ A ⟶ B)
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.sat B ((W.η.arr f).map X) = f.map (W.sat A X) :=
  (h.saturated.map_of_epi hf e ((h.ker_le_sat_iff hf.src).mpr l)).sat_eq
    (h.eta_map_sat hf.src)

end Reg

theorem Bundle.sat_ker {W : Coh} {A B} {f : W.C.Arr} (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) : W.sat A (W.η.arr f).ker = f.ker :=
  (b.saturated_ker hf).sat_eq (W.η.cut_kerT f)

/-! ## Degree -/

theorem charge_sat (A X) : W.charge (W.sat A X) = W.deg A X := rfl

@[simp] theorem deg_full (A) : W.deg A (W.η.ob A).full = W.d A := by
  rw [deg, sat_full, charge_full]

theorem Bundle.deg_bot {W : Coh} {A} (a : W.Bundle A) : W.deg A ⊥ = 0 := by
  rw [deg, a.sat_bot, W.charge.zero]

theorem charge_le_deg (u : U ≤ A.full) (e : W.η.cut U = X) : W.charge U ≤ W.deg A X := by
  subst X
  exact W.charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm

theorem sat_eq_of_le (u : U ≤ A.full) (e : W.η.cut U = X) (l : W.deg A X ≤ W.charge U) :
    W.sat A X = U := by
  subst X
  exact (W.eq_of_charge_le (W.le_sat u) (W.sat_of_cut u).1.le (W.sat_of_cut u).2.symm l).symm

theorem Saturated.deg_eq {W : Coh} {A U X} (h : W.Saturated A U) (e : W.η.cut U = X) :
    W.deg A X = W.charge U := by
  rw [deg, h.sat_eq e]

namespace Reg
variable {W}

theorem le_deg_map (h : W.Reg A X) (hf : f :ₒ A ⟶ B) (m : f.Mono) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) := by
  have := W.charge_le_deg (show _ ≤ B.full by wt) (h.eta_map_sat hf.src)
  rwa [W.charge.map_mono_arr m (by wt), charge_sat] at this

theorem deg_map_of_mono (h : W.Reg A X) (hf : f :ₒ A ⟶ B) (m : f.Mono)
    (k : W.Saturated B f.im) :
    W.deg B ((W.η.arr f).map X) = W.deg A X := by
  rwₒ [deg, h.sat_map_of_mono hf m k, W.charge.map_mono_arr m, charge_sat]

theorem deg_map_of_iso (h : W.Reg A X) (hf : f :ₒ A ⟶ B) (i : f.Iso) :
    W.deg B ((W.η.arr f).map X) = W.deg A X :=
  h.deg_map_of_mono hf i.mono (by rw [i.epi.im, hf.tgt]; exact W.saturated_full B)

theorem deg_map_of_epi (h : W.Reg A X) (hf : f :ₒ A ⟶ B)
    (e : f.Epi) (l : (W.η.arr f).ker ≤ X) :
    W.deg B ((W.η.arr f).map X) = W.deg A X - W.charge f.ker := by
  rwₒ [deg, h.sat_map_of_epi hf e l, W.charge.map_eq_gap, Charge.gap,
    inf_eq_right.mpr ((h.ker_le_sat_iff hf.src).mpr l), charge_sat]

theorem deg_comap_of_mono (h : W.Reg B Y) (hf : f :ₒ A ⟶ B) (m : f.Mono)
    (k : W.Saturated B f.im) (l : Y ≤ (W.η.arr f).im) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y := by
  have le : W.sat B Y ≤ f.im := by
    rwa [k.le_iff h.sat_le, h.eta_sat, W.η.cut_imT]
  rw [deg, h.sat_comap hf, W.charge.comap_mono_arr m, inf_eq_right.mpr le, charge_sat]

theorem deg_comap_of_epi (h : W.Reg B Y) (hf : f :ₒ A ⟶ B) (e : f.Epi) :
    W.deg A ((W.η.arr f).comap Y) = W.deg B Y + W.charge f.ker := by
  rw [deg, h.sat_comap hf, W.charge.comap, e.im, hf.tgt,
    inf_eq_right.mpr h.sat_le, charge_sat]

end Reg

/-! ## Supermodularity -/

theorem supermod (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  unfold deg
  rw [← W.charge.val, h.sat_inf k]
  exact add_le_add le_rfl (W.charge_le_deg (by wt) (h.eta_sup_sat k))

/-- Exact balance with unsaturated sum. -/
theorem map_balance (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.charge (W.sat B Y ⊔ f.map (W.sat A X)) := by
  have eq := W.charge.gap_map f (show W.sat A X ≤ _ by wt) (W.sat B Y)
  rw [W.charge.gap_eq_sup, sup_comm, Charge.gap] at eq
  unfold deg
  rw [h.sat_inf (k.comap h.bundle hf), k.sat_comap hf]
  exact (sub_eq_sub_iff_add_eq_add.mp eq.symm).trans (add_comm ..)

theorem eta_sup_map_sat (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat B Y ⊔ f.map (W.sat A X)) = Y ⊔ (W.η.arr f).map X := by
  rw [W.η.cut_sup, k.eta_sat, h.eta_map_sat hf.src]

theorem map_supermod (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B (Y ⊔ (W.η.arr f).map X) := by
  rw [W.map_balance hf h k]
  exact add_le_add le_rfl (W.charge_le_deg (by wt) (W.eta_sup_map_sat hf h k))

theorem deg_ker_im (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    W.d A ≤ W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im := by
  have eq : W.charge f.im + W.charge f.ker = W.d A := by
    rw [← hf.src]; exact W.charge.arr_add_ker f
  rw [← eq, deg, b.sat_ker hf, add_comm]
  exact add_le_add le_rfl (W.charge_le_deg (by wt) (W.η.cut_imT f))

end OAI.NumberTheory.BSD.RADCOM.Coh
