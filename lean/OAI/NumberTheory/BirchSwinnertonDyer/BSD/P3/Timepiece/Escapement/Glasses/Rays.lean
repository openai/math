module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Strand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module

/-!
# Gates and rays
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

/-! ## Identify a live value at a loose twist of the pin width -/

section

open P2 SharedCat Strand Filter Category
open scoped Cut

variable {p : Nat.Primes} {C : Type*} [Category* C]
variable {F G : Strand p ⥤ C}

namespace Live

def Stays (x y : Live p) : Prop :=
  x = y ∨ ∃ d : Pin p, apart d.val x.pin.val ∧ x.shift d = y

theorem stays_refl (x : Live p) : x.Stays x := .inl rfl

theorem Stays.le {x y : Live p} (h : x.Stays y) : x ≤ y := by
  rcases h with rfl | ⟨d, -, rfl⟩
  · exact le_rfl
  · exact le_shift ..

theorem Stays.iso {x y : Live p} (h : x.Stays y) (a : Light F) :
    IsIso (thread F (j h.le)) := by
  rcases h with rfl | ⟨d, hd, rfl⟩
  · rw [thread_refl]; infer_instance
  · exact a.dry x d hd

/-- Test gate width: equal to the size of the actual leaf pin. -/
def size (x : Live p) : Cut ℝ :=
  ⟨mass x.pin.val, map_nonneg _ x.pin.property⟩

theorem width_shift (x : Live p) (d : Pin p) :
    width (x.shift d).g = width x.g + mass d.val := by
  simp [shift, width, add_right_comm]

end Live

/-- Pedestal to transport tests to a live pin. -/
structure Focus (x : Live p) where
  base : Loose p
  width_eq : width base.val = x.size.val
  peak : Live p
  here : x.Stays peak
  there : Live.Stays ⟨base.val, x.pin⟩ peak

theorem focus_high {x : Live p} (h : x.size.val ≤ width x.g) :
    ∃ m : Focus x, m.peak = x := by
  obtain ⟨d, m, n, -⟩ := exists_far_pin x.pin x.pin (sub_nonneg.mpr h)
  let g : Glint p := (x.g.1 - d.val, x.g.2)
  let y : Live p := ⟨g, x.pin⟩
  have eq : y.shift d = x :=
    congrArg (fun r => Live.mk (r, _) _) (sub_add_cancel x.g.1 d.val)
  have e : width g = x.size.val :=
    calc
      width y.g = width x.g - mass d.val :=
        eq_sub_of_add_eq ((y.width_shift d).symm.trans (congrArg (fun t => width t.g) eq))
      _ = x.size.val := by rw [m, sub_sub_cancel]
  exact ⟨⟨⟨g, e.symm ▸ x.size.property⟩, e, x, x.stays_refl, .inr ⟨d, n, eq⟩⟩, rfl⟩

instance (x : Live p) : Nonempty (Focus x) := by
  rcases le_total (width x.g) x.size.val with h | h
  · obtain ⟨d, m, n, -⟩ := exists_far_pin x.pin x.pin (sub_nonneg.mpr h)
    let z := x.shift d
    have e : width z.g = x.size.val := by rw [x.width_shift, m, add_sub_cancel]
    exact ⟨⟨⟨z.g, e.symm ▸ x.size.property⟩, e, z, .inr ⟨d, n, rfl⟩, z.stays_refl⟩⟩
  · exact ⟨(focus_high h).choose⟩

section

variable {s t u : Strand p}
variable (h : s ≤ u) (k : t ≤ u)
variable (ah : IsIso (thread F h)) (ak : IsIso (thread F k))

/-- Transport on a cospan. -/
def refract : F.obj s ≅ F.obj t :=
  letI := ah; letI := ak
  asIso (thread F h) ≪≫ (asIso (thread F k)).symm

@[reassoc]
theorem refract_spec :
    (refract h k ah ak).hom ≫ thread F k = thread F h := by
  change (_ ≫ inv (thread F k)) ≫ _ = _
  rw [assoc, IsIso.inv_hom_id, comp_id]; rfl

@[reassoc]
theorem refract_nat (bh : IsIso (thread G h)) (bk : IsIso (thread G k)) (η : F ⟶ G) :
    (refract h k ah ak).hom ≫ η.app t = η.app s ≫ (refract h k bh bk).hom := by
  rw [← cancel_mono (thread G k), assoc, ← thread_nat, refract_spec_assoc, assoc,
    refract_spec, thread_nat]

end

namespace Focus

variable {x : Live p} (m : Focus x)

theorem up : loose m.base ≤ live m.peak :=
  (pin ..).trans (j m.there.le)

theorem iso_up (a : Light F) : IsIso (thread F m.up) := by
  rw [← thread_comp F (pin ..) (j m.there.le)]
  have := a.focus m.base x.pin m.width_eq
  have := m.there.iso a
  infer_instance

def aim (a : Light F) : F.obj (loose m.base) ≅ F.obj (live x) :=
  refract m.up (j m.here.le) (m.iso_up a) (m.here.iso a)

@[reassoc]
theorem aim_nat (a : Light F) (b : Light G) (η : F ⟶ G) :
    (m.aim a).hom ≫ η.app (live x) = η.app (loose m.base) ≫ (m.aim b).hom :=
  refract_nat ..

end Focus

theorem Light.epi (a : Light F) {x : Live p} (h : x.High) : Epi (thread F (wake h)) := by
  obtain ⟨⟨s, w, t, hx, hs⟩, e⟩ := focus_high h
  change t = x at e
  subst t
  let m : Focus x := ⟨s, w, x, hx, hs⟩
  refine @epi_of_epi _ _ _ _ _ (thread F (l (show s ≤ Live.openAt h from m.up))) _ ?_
  rw [thread_comp]
  have : IsIso (thread F m.up) := m.iso_up a
  exact inferInstanceAs (Epi (thread F m.up))

end

/-! ## Reading loose twists at fresh gates -/

section

open P2 SharedCat Strand Filter Category
open Belfry (Bright arch)
open scoped Cut

variable {p : Nat.Primes} {C : Type*} [Category* C]
variable {F G : Strand p ⥤ C}

/-- Available twists for a gate. -/
abbrev Clears (v : Place ℚ) (p : Nat.Primes) :=
  { g : Glint p // Bright v g.1 }

theorem clears_above {v} (g g' : Clears v p) :
    ∃ k, g ≤ k ∧ g' ≤ k := by
  obtain ⟨s, h, t⟩ := exists_ge_ge g.val.2 g'.val.2
  exact ⟨⟨(_, s), g.property.sup g'.property⟩, ⟨le_sup_left, h⟩, le_sup_right, t⟩

open RefinesPole (pinCut)

namespace Focus

variable {x : Live p} (m : Focus x)

/-- Gates fresh relative to the reference. -/
def openG : Set (Place ℚ) :=
  {v | v ≠ .finite p ∧ v ≠ arch ∧ Bright v m.base.val.1}

theorem openG_cofinite : m.openG ∈ cofinite :=
  (eventually_cofinite_ne _).and ((eventually_cofinite_ne _).and (Bright.cofinite _))

variable {v : Place ℚ} (hv : v ∈ m.openG)

def gray : Clears v p :=
  ⟨m.base.val, hv.2.2⟩

abbrev stop (x : Live p) (g : Clears v p) := live (Live.mk g.val (pinCut (RefinedPole p) v x.size))

theorem walk (x : Live p) {g k : Clears v p} (h : g ≤ k) : stop x g ≤ stop x k :=
  j (Live.mono _ h)

theorem rise {k} (h : m.gray hv ≤ k) : loose m.base ≤ stop x k := h

variable {m}

include hv in
theorem iso_walk (a : Light F) {g k : Clears v p} (h : g ≤ k) :
    IsIso (thread F (walk x h)) :=
  a.isolate v x.size hv.1 h (k.property.sub g.property)

theorem iso_rise (a : Light F) {k} (h : m.gray hv ≤ k) :
    IsIso (thread F (m.rise hv h)) := by
  have : IsIso (thread F (m.rise hv le_rfl)) := a.focus m.base (pinCut (RefinedPole p) v x.size)
    (m.width_eq.trans (RefinesPole.mass_pinCut ..).symm)
  have := iso_walk hv a h
  rw [← thread_comp F (m.rise hv le_rfl) (walk x h)]
  infer_instance

variable (a : Light F)

def cap (g : Clears v p) := (clears_above g (m.gray hv)).choose

theorem cap_spec (g : Clears v p) : g ≤ cap hv g ∧ m.gray hv ≤ cap hv g :=
  (clears_above g (m.gray hv)).choose_spec

def bend (g : Clears v p) : F.obj (stop x g) ≅ F.obj (loose m.base) :=
  refract (walk x (cap_spec hv g).1) (m.rise hv (cap_spec hv g).2)
    (iso_walk hv a (cap_spec hv g).1) (iso_rise hv a (cap_spec hv g).2)

theorem bend_nat (b : Light G) (η : F ⟶ G) (g : Clears v p) :
    (bend hv a g).hom ≫ η.app (loose m.base) = η.app (stop x g) ≫ (bend hv b g).hom :=
  refract_nat ..

theorem bend_spec {g k : Clears v p} (h : g ≤ k) (hk : m.gray hv ≤ k) :
    (bend hv a g).hom ≫ thread F (m.rise hv hk) = thread F (walk x h) := by
  obtain ⟨t, hc, ht⟩ := clears_above (cap hv g) k
  have := iso_walk hv a ht
  rw [← cancel_mono (thread F (walk x ht)), thread_comp, assoc, thread_comp,
    ← thread_comp F (m.rise hv (cap_spec hv g).2) (walk x hc), bend,
    refract_spec_assoc, thread_comp]

@[reassoc]
theorem walk_bend {g k : Clears v p} (h : g ≤ k) :
    thread F (walk x h) ≫ (bend hv a k).hom = (bend hv a g).hom := by
  obtain ⟨h₁, h₂⟩ := cap_spec hv k
  have := iso_rise hv a h₂
  rw [← cancel_mono (thread F (m.rise hv h₂)), assoc, bend_spec _ _ h₁ h₂,
    bend_spec _ _ (h.trans h₁) h₂, thread_comp]

/-- Identification of an observation through a gate with the reference value. -/
def lens (g : Clears v p) : F.obj (stop x g) ≅ F.obj (live x) :=
  bend hv a g ≪≫ m.aim a

theorem walk_lens {g k : Clears v p} (h : g ≤ k) :
    thread F (walk x h) ≫ (lens hv a k).hom = (lens hv a g).hom := by
  rw [lens, lens, Iso.trans_hom, Iso.trans_hom, walk_bend_assoc _ _ h]

theorem lens_nat (b : Light G) (η : F ⟶ G) (g : Clears v p) :
    (lens hv a g).hom ≫ η.app (live x) = η.app (stop x g) ≫ (lens hv b g).hom := by
  rw [lens, lens, Iso.trans_hom, Iso.trans_hom, assoc, m.aim_nat _ b, ← assoc,
    bend_nat _ _ b, assoc]

variable (m)

def Clear (s : Loose p) (v : Place ℚ) : Prop :=
  v ∈ m.openG ∧ Bright v s.val.1

theorem clear_cofinite (s : Loose p) : ∀ᶠ v in cofinite, m.Clear s v :=
  (show ∀ᶠ v in cofinite, v ∈ m.openG from m.openG_cofinite).and (Bright.cofinite _)

variable {m} {s t : Loose p}

/-- Read the value at a loose twist through a fresh gate. -/
def shine (hs : m.Clear s v) : F.obj (loose s) ⟶ F.obj (live x) :=
  thread F (pin s (pinCut (RefinedPole p) v x.size)) ≫ (lens hs.1 a ⟨s.val, hs.2⟩).hom

@[reassoc]
theorem shine_nat (b : Light G) (η : F ⟶ G) (hs : m.Clear s v) :
    shine a hs ≫ η.app (live x) = η.app (loose s) ≫ shine b hs := by
  rw [shine, shine, assoc, lens_nat _ _ b, thread_nat_assoc]

@[reassoc]
theorem thread_shine (h : s ≤ t) (hs : m.Clear s v) (ht : m.Clear t v) :
    thread F (l h) ≫ shine a ht = shine a hs := by
  rw [shine, shine, ← walk_lens hs.1 a (show (⟨_, hs.2⟩ : Clears v p) ≤ ⟨_, ht.2⟩ from h),
    thread_comp_assoc, thread_comp_assoc]

theorem shine_iso (hw : width s.val = x.size.val) (hs : m.Clear s v) :
    IsIso (shine a hs) := by
  have := a.focus s (pinCut (RefinedPole p) v x.size) (hw.trans (RefinesPole.mass_pinCut ..).symm)
  rw [shine]
  infer_instance

theorem shine_base (h : m.Clear m.base v) : shine a h = (m.aim a).hom := by
  have key := bend_spec h.1 a le_rfl le_rfl
  rw [thread_refl] at key
  change thread F (m.rise h.1 le_rfl) ≫ (bend h.1 a (m.gray h.1)).hom ≫ _ = _
  rw [← cancel_epi (bend h.1 a (m.gray h.1)).hom, ← assoc, key, id_comp]

end Focus

end

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
