module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeBasic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- The context on a free sector-I port and seed, carrying the probe itself. -/
@[simps]
def port (P : Raw L X) (I : Sector) : Ctx L (fun i => X i × P.Y i) where
  A i := (Env.atom I (X i)).prod (P.B i)
  b := P.b
  sep := P.sep

def len (P : Raw L X) (I : Sector) : Asymptotic u :=
  (P.port I).price - P.seed.price

theorem typed_port (P : Raw L X) (I : Sector) :
    (P.port I).Typed I (fun _ => Prod.fst) :=
  .of_forall fun _ => Env.local_atom.mp Env.local_fst

theorem supplies_port [Costs] (P : Raw L X) (I : Sector) :
    (P.port I).Supplies P (fun _ => Prod.fst) :=
  Ctx.Occurs.supplies ⟨fun _ => Prod.snd, .of_forall fun _ => Env.local_snd,
    Ctx.free_valid P.valid (.of_forall fun _ => ⟨0, by rw [zero_add]; exact (Body.comap_id _).symm⟩)⟩

end Raw

namespace Ctx

/-- Exchange seeds and change variable in the port. -/
def portSwap {A G U V : Type} [AddCommGroup G] (x : A → G) :
    (A × (G × V)) × U ≃ (A × (G × U)) × V where
  toFun z := ((z.1.1, x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_swap (P Q : Raw L X)
    {Γ : Ctx L C} {x : ∀ i, C i → X i} (hx : Γ.Typed I x) :
    ((Γ.prod (P.port I)).att Q (fun i z => -x i z.1 + z.2.1)).Iso
      ((Γ.prod (Q.port I)).att P (fun i z => x i z.1 + z.2.1))
      (fun i => portSwap (x i)) where
  env := by
    refine hx.mono fun i hi => Env.isIso_iff.mpr ⟨?_,?_⟩
    · rintro J _ _ ⟨⟨hc,hy,hv⟩,hu⟩
      exact ⟨⟨hc,(additiveEnv_atom I).add (Env.local_atom.mpr hi hc) hy,hu⟩,hv⟩
    · rintro J _ _ ⟨⟨hc,hy,hu⟩,hv⟩
      have ha := additiveEnv_atom (X := X i) I
      exact ⟨⟨hc,ha.add (ha.neg (Env.local_atom.mpr hi hc)) hy,hv⟩,hu⟩
  body := .of_forall fun i => by
    simp only [prod_b, att_b, Raw.port_b, Body.comap_add, Body.comap_comap,
      Function.comp_def, portSwap, Equiv.coe_fn_mk, neg_add_cancel_left]
    exact add_right_comm ..

variable [Costs]
variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem port_mixed (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    (Γ.prod (Q.port I)).inc P (fun i z => x i z.1 + z.2.1) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have h : (Γ.prod (P.port I)).inc Q (fun i z => -x i z.1 + z.2.1) =
      (P.port I).inc Q (fun _ => Prod.fst) :=
    ((hq.neg.ext (Γ.prod_ext_left (P.port I))).inc_add (fun _ z => z.2.1)).trans
      (inc_prod_right Γ (P.port I) Q (fun _ => Prod.fst))
  rw [← h, inc, inc, (port_swap P Q hx).price, price_prod, price_prod]
  unfold Raw.len
  abel

theorem port_reciprocity (P Q : Raw L X) (I : Sector) :
    (Q.port I).inc P (fun _ => Prod.fst) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have hx : P.seed.Typed I (fun i _ => (0 : X i)) :=
    .of_forall fun _ _ _ _ => rfl
  rw [← port_mixed P hx (supplies_const ..)]
  simp only [zero_add]
  rw [← inc_prod_right P.seed (Q.port I) P (fun _ => Prod.fst)]

/-- The universal increment bound. -/
theorem inc_le_port (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Q.port I).inc P (fun _ => Prod.fst) :=
  (Γ.inc_le_inc_add (Q.port I) P x (fun _ => Prod.fst)).trans
    (le_of_eq (add_right_cancel
      ((port_mixed P hx hq).trans (port_reciprocity P Q I).symm)))

end Ctx

namespace Probe

/-- Length, the port cost above seed cost. -/
@[no_expose] def len (P : Probe L I X) : Asymptotic u := P.rep.len I

theorem len_def (P : Probe L I X) : P.len = P.rep.len I := by unfold len; rfl

variable [Costs]

theorem port_inc_eq_zero {P Q : Raw L X} :
    (Q.port I).inc P (fun _ => Prod.fst) = 0 ↔ mk I P ≤ mk I Q := by
  rw [mk_le_mk]
  constructor
  · intro h _ _ _ Γ x hx hq _ _ _ Δ f he
    exact le_antisymm ((Ctx.inc_le_port P (hx.ext he) (hq.ext he)).trans h.le)
      (Δ.inc_nonneg ..)
  · intro h
    exact (h _ _ _ (Q.typed_port I) (Q.supplies_port I)).inc

theorem len_mono_mk {P Q : Raw L X} (h : mk I P ≤ mk I Q) :
    P.len I ≤ Q.len I := by
  have he := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h, zero_add] at he
  exact (le_add_of_nonneg_left ((P.port I).inc_nonneg ..)).trans he.le

theorem len_mk (I : Sector) (P : Raw L X) : (mk I P).len = P.len I :=
  le_antisymm (len_mono_mk (mk_rep _).le) (len_mono_mk (mk_rep _).ge)

variable {P Q : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) := by
  intro P Q h
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  have e := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h.le, zero_add] at e
  have hpos : 0 < (P.port I).inc Q (fun _ => Prod.fst) :=
    lt_of_le_of_ne ((P.port I).inc_nonneg ..) (Ne.symm (mt port_inc_eq_zero.mp h.not_ge))
  rw [len_mk, len_mk, ← e]
  exact lt_add_of_pos_left _ hpos

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) :=
  len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  h.eq_or_lt.resolve_right (fun k => (len_strictMono k).ne hl)

theorem eq_of_len_le (h : P ≤ Q) (hl : Q.len ≤ P.len) : P = Q :=
  eq_of_len h (le_antisymm (len_mono h) hl)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
