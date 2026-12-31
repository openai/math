module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.Analysis.AsymptoticField.MovingDomain.HigherDerivativeBounds
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.Analysis.AsymptoticField.NI

/-!
# Calculus of run prices

* Combining time/space estimates (`both`); primitives on product regions (`prim`).
* Derivatives (`Timed` and `Watch`, with bridges to `Duty`).
* Integration by parts against waves (`Crest.primitive`, `Run.Good.parts`).

The methods work also outside column control. No dependency on schedule or geometry.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {k : Run X} {x : X} {a t : 𝓡}

namespace Run

theorem combine (ht : k.time.OK) (hx : k.land.OK) : k.sheet.OK where
  open_dom := ht.open_dom.prod hx.open_dom
  zero hp := .inl ⟨rfl, ht.zero hp.1⟩
  move := by
    rintro ⟨a, x⟩ ⟨v, w⟩ ⟨ha, h⟩ (⟨e, hv⟩ | ⟨e, hv⟩) t hq
    · change w = 0 at e; subst w
      obtain ⟨hm, he⟩ := ht.move ha hv t hq
      simp at he
      simpa [sheet, h, he] using hm
    · change v = 0 at e; subst v
      obtain ⟨hm, he⟩ := hx.move h hv t hq
      simpa [sheet, ha, he] using hm
  span := by
    let M := Submodule.span 𝓡 {v | ∀ x ∈ k.sheet.dom, v ∈ k.sheet.dir x}
    have hl : ⊤ ≤ M.comap (LinearMap.inl 𝓡 𝓡 X) := by
      rw [← ht.span, Submodule.span_le]
      exact fun v hv => show (v, 0) ∈ M from
        Submodule.subset_span (fun _ hp => .inl ⟨rfl, hv _ hp.1⟩)
    have hr : ⊤ ≤ M.comap (LinearMap.inr 𝓡 𝓡 X) := by
      rw [← hx.span, Submodule.span_le]
      exact fun v hv => show (0, v) ∈ M from
        Submodule.subset_span (fun _ hp => .inr ⟨rfl, hv _ hp.2⟩)
    apply top_unique
    rintro ⟨a, x⟩ _
    have ha : (a, 0) ∈ M := @hl a trivial
    have h : (0, x) ∈ M := @hr x trivial
    change (a, x) ∈ M
    simpa using M.add_mem ha h

theorem Good.ok (h : k.Good) : k.sheet.OK := combine h.time h.land

/-- Time margin only. Useful when land has passive parameters so
doesn't need to have open domain or spanning directions. -/
structure Short (k : Run X) : Prop where
  op : IsOpen k.time.dom
  ord : k.time.dom.OrdConnected
  diameter : ∀ t ∈ k.time.dom, ∀ u ∈ k.time.dom, ‖u - t‖ ≤ 1
  widths : ∀ t ∈ k.time.dom, ∀ v ∈ k.time.dir t, ‖v‖ ≤ 1

theorem Good.short (h : k.Good) : k.Short :=
  ⟨h.time.open_dom, h.ord, h.diameter, h.widths⟩

end Run

variable {X₀ : ℕ → Type} [Model X X₀]

namespace Run

omit [Model X X₀] in
lemma rows {p : 𝓡 × X} {v} (hr : Ray k.sheet p v) :
    Ray k.time p.1 v.1 ∧ Ray k.land p.2 v.2 ∧ (v.2 = 0 ∨ v.1 = 0) := by
  have tm : ∀ t ∈ slit, p.1 + t • v.1 ∈ k.time.dom := fun t h => (hr.stays t h).1
  have ld : ∀ t ∈ slit, p.2 + t • v.2 ∈ k.land.dom := fun t h => (hr.stays t h).2
  rcases hr.dir with ((⟨h, e⟩ | ⟨h, e⟩) | rfl)
  · exact ⟨⟨.inl e, tm⟩, ⟨.inr h, ld⟩, .inl h⟩
  · exact ⟨⟨.inr h, tm⟩, ⟨.inl e, ld⟩, .inr h⟩
  · exact ⟨⟨.inr rfl, tm⟩, ⟨.inr rfl, ld⟩, .inl rfl⟩

theorem clock (k : Run X) : k.sheet.Maps k.time Prod.fst :=
  ⟨NearlyInternalOn.id.fst, fun _ hp => hp.1, fun _ v hr =>
    ⟨v.1, (rows hr).1.dir, fun _ _ => rfl⟩⟩

theorem place (k : Run X) : k.sheet.Maps k.land Prod.snd :=
  ⟨NearlyInternalOn.id.snd, fun _ hp => hp.2, fun _ v hr =>
    ⟨v.2, (rows hr).2.1.dir, fun _ _ => rfl⟩⟩

theorem row (k : Run X) (hx : x ∈ k.land.dom) :
    k.time.Maps k.sheet (fun t => (t, x)) :=
  ⟨NearlyInternalOn.id.prod (.const _), fun _ ht => ⟨ht, hx⟩, fun _ v hr =>
    ⟨(v, 0), hr.dir.imp (fun hv => .inl ⟨rfl, hv⟩) (fun e => by rw [e]; rfl),
      fun _ _ => by simp⟩⟩

theorem atTime (k : Run X) (ht : t ∈ k.time.dom) :
    k.land.Maps k.sheet (fun x => (t, x)) :=
  ⟨(NearlyInternalOn.const _).prod .id, fun _ hx => ⟨ht, hx⟩, fun _ v hr =>
    ⟨(0, v), hr.dir.imp (fun hv => .inr ⟨rfl, hv⟩) (fun e => by rw [e]; rfl),
      fun _ _ => by simp⟩⟩

end Run

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀]

variable {f : 𝓡 × X → Y} {A : ℝ}

namespace Run

/-- Glue two slice fees with nearly-internality on the product. -/
theorem both (ha : 0 ≤ A) (hn : NearlyInternalOn f k.sheet.dom)
    (ht : ∀ x ∈ k.land.dom, LineExtensionBound k.time (fun t => f (t, x)) A)
    (hx : ∀ t ∈ k.time.dom, LineExtensionBound k.land (fun x => f (t, x)) A) :
    LineExtensionBound k.sheet f A := by
  refine LineExtensionBound.mk' ha hn (fun p v hr => ?_)
  obtain ⟨rayT, rayX, e | e⟩ := rows hr
  · refine ((ht _ hr.mem.2).fare rayT).congr fun _ _ => ?_
    congr 1
    ext <;> simp [e]
  · refine ((hx _ hr.mem.1).fare rayX).congr fun _ _ => ?_
    congr 1
    ext <;> simp [e]

variable [ModelVectorSpace Y Y₀]

/-- Promote a fee in each element of the land via a paid time derivative.
Only width × derivative needs to fit. -/
theorem promote [FiniteDimensional 𝓡 Y]
    {g : 𝓡 × X → Y} {B} (ha : 0 ≤ A)
    (hn : NearlyInternalOn g k.sheet.dom)
    (land : ∀ t ∈ k.time.dom, LineExtensionBound k.land (fun x => g (t, x)) A)
    (hf : LineExtensionBound k.sheet f B)
    (hd : ∀ p ∈ k.sheet.dom, HasDerivAt (fun t => g (t, p.2)) (f p) p.1)
    (hw : ∀ t ∈ k.time.dom, ∀ v ∈ k.time.dir t, ‖v‖ * B ≤ A) :
    LineExtensionBound k.sheet g A := by
  refine both ha hn (fun x hx => LineExtensionBound.mk' ha (hn.holdRight hx)
    (fun t v hr => ?_)) land
  refine (((hf.comp (k.row hx)).fare hr).fare_prim_width (f := fun u => f (u, x))
    (hn.holdRight hx) (fun u hu => hd (u, x) ⟨hu, hx⟩) hr.stays).mono (max_le ?_ ?_)
  · exact (land t hr.mem).bound hx
  · exact hr.dir.elim (hw _ hr.mem _) (fun e => by simp [e, ha])

namespace Short

variable (h : k.Short) (ha : a ∈ k.time.dom)
include h ha

omit [NormedSpace 𝓡 X] in
theorem prim_ni (hf : NearlyInternalOn f k.sheet.dom) :
    NearlyInternalOn (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) k.sheet.dom :=
  NearlyInternalOn.ci (hf.comp (by fun_prop) (fun _ hp =>
    ⟨h.ord.uIcc_subset ha hp.1.1 hp.2, hp.1.2⟩)) (.const _) NearlyInternalOn.id.fst

omit [NormedSpace 𝓡 X] in
theorem prim_deriv (hf : NearlyInternalOn f k.sheet.dom) {p} (hp : p ∈ k.sheet.dom) :
    HasDerivAt (fun u => intervalIntegral a u fun t => f (t, p.2)) (f p) p.1 :=
  (hasDerivWithinAt_intervalIntegral h.ord (hf.holdRight hp.2) ha hp.1).hasDerivAt
    (h.op.mem_nhds hp.1)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 Y]

theorem segment (ht : t ∈ k.time.dom) (hf : LineExtensionBound k.sheet f A) :
    LineExtensionBound k.land (fun x => intervalIntegral a t fun u => f (u, x)) (‖t - a‖ * A) :=
  LineExtensionBound.ci (hf.ni.comp (by fun_prop) (fun _ hp => ⟨h.ord.uIcc_subset ha ht hp.2, hp.1⟩))
    (fun _ hu => hf.comp (k.atTime (h.ord.uIcc_subset ha ht hu)))

theorem prim (hf : LineExtensionBound k.sheet f A) :
    LineExtensionBound k.sheet (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) A :=
  promote hf.nonneg (h.prim_ni ha hf.ni)
    (fun _ ht => (h.segment ha ht hf).mono
      (mul_le_of_le_one_left hf.nonneg (h.diameter _ ha _ ht))) hf
    (fun _ => h.prim_deriv ha hf.ni)
    (fun _ ht _ hv => mul_le_of_le_one_left hf.nonneg (h.widths _ ht _ hv))

end Short

namespace Good

variable (h : k.Good) (ha : a ∈ k.time.dom)
include h ha
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 Y]

theorem prim (hf : LineExtensionBound k.sheet f A) :
    LineExtensionBound k.sheet (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) A :=
  h.short.prim ha hf

variable [FiniteDimensional 𝓡 X]
variable {p : 𝓡 × X} (hp : p ∈ k.sheet.dom)
include hp

section
omit ha

theorem regAt (hf : LineExtensionBound k.sheet f A) : RegularAt f p :=
  (hf.reg h.ok).regAt (h.ok.open_dom.mem_nhds hp)

/-- The time-column derivative in a paid signal. -/
theorem tick (hf : LineExtensionBound k.sheet f A) :
    HasDerivAt (fun t => f (t, p.2)) (dirDerivWithin univ (1, 0) f p) p.1 :=
  hasDerivAt_dirDerivWithin_left (hf.diff h.ok hp)

theorem dirDerivWithin_place (hf : LineExtensionBound k.sheet f A) (v) :
    dirDerivWithin univ (0, v) f p = dirDerivWithin univ v (fun x => f (p.1, x)) p.2 :=
  (((h.regAt hp hf).cdat _).comp (f := fun x => (p.1, x))
    ((HasRegularDerivAlongAt.const _).prod .id)).eqn.symm

end

theorem prim_tick (hf : LineExtensionBound k.sheet f A) :
    dirDerivWithin univ (1, 0) (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) p = f p :=
  (h.tick hp (h.prim ha hf)).unique (h.short.prim_deriv ha hf.ni hp)

/-- Commutation with a label derivative. -/
theorem prim_place (hf : LineExtensionBound k.sheet f A) (v) :
    dirDerivWithin univ (0, v) (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) p =
      intervalIntegral a p.1 fun t => dirDerivWithin univ (0, v) f (t, p.2) := by
  have hi := h.ord.uIcc_subset ha hp.1
  have hr : RegularOn (fun q : X × 𝓡 => f (q.2, q.1)) (k.land.dom ×ˢ uIcc a p.1) :=
    (hf.reg h.ok).comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hq => ⟨hi hq.2, hq.1⟩)
  rw [h.dirDerivWithin_place hp (h.prim ha hf)]
  exact (RegularOn.cds_intervalIntegral_const_open
    (f := fun x t => f (t, x)) hr h.land.open_dom hp.2 [v]).trans
    (intervalIntegral_congr fun t ht => (h.dirDerivWithin_place
      (p := (t, p.2)) ⟨hi ht, hp.2⟩ hf v).symm)

end Good

end Run

/-! ## Prices including derivatives -/

variable {ways : Set (X → X)}

def landWays (w : Set (X → X)) : Set (𝓡 × X → 𝓡 × X) :=
  (fun v p => (0, v p.2)) '' w

lemma Watch.bridge (hf : Watch k ways f A) (ok : k.sheet.OK) :
    Duty ok (landWays ways) f A :=
  ⟨hf.bill, by rintro _ ⟨v, hv, rfl⟩; exact hf.space v hv⟩

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Duty.watch
    {ok : k.sheet.OK} (hf : Duty ok (landWays ways) f A) :
    Watch k ways f A :=
  ⟨hf.loan, fun v hv => hf.rate _ ⟨v, hv, rfl⟩⟩

lemma Timed.bridge (hf : Timed k f A) (ok : k.sheet.OK) :
    Duty ok {fun _ => (1, 0)} f A :=
  ⟨hf.bill, by rintro _ rfl; exact hf.rate⟩

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Duty.timed
    {ok : k.sheet.OK} (hf : Duty ok {fun _ => (1, 0)} f A) :
    Timed k f A :=
  ⟨hf.loan, hf.rate _ rfl⟩

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

section
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma Watch.prim (hf : Watch k ways f A) (h : k.Good) {a} (ha : a ∈ k.time.dom) :
    Watch k ways (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) A :=
  ⟨h.prim ha hf.bill, fun v hv => (h.prim ha (hf.space v hv)).congr
    (fun _ hp => h.prim_place ha hp hf.bill _)⟩

lemma timed_of_hasDerivAt (h : k.Good) {g : 𝓡 × X → Y} {B}
    (hf : LineExtensionBound k.sheet f A) (hab : A ≤ B)
    (hd : ∀ p ∈ k.sheet.dom, HasDerivAt (fun t => f (t, p.2)) (g p) p.1)
    (hg : LineExtensionBound k.sheet g B) : Timed k f B :=
  ⟨hf.mono hab, hg.congr (fun p hp => (h.tick hp hf).unique (hd p hp))⟩

/-- On a spacetime ray, the error of freezing just time. -/
lemma Timed.swing (hf : Timed k f A) (hk : k.Good)
    {p v : 𝓡 × X} (hr : Ray k.sheet p v) :
    Fare (fun z => f (p + z • v) - f (p.1, p.2 + z • v.2)) (‖v.1‖ * A) := by
  have nn := mul_nonneg (norm_nonneg v.1) hf.bill.nonneg
  obtain ⟨ray, -, e | e⟩ := Run.rows hr
  · have row := k.row hr.mem.2
    have fee := (hf.rate.comp row).fare ray
    refine ((fee.fare_prim_width ((hf.bill.comp row).ni.sub (.const (f p)))
      (fun t ht => (hk.tick (p := (t, p.2)) ⟨ht, hr.mem.2⟩ hf.bill).sub_const _)
      ray.stays).mono (show _ ≤ ‖v.1‖ * A by simp [nn])).congr (fun z _ => ?_)
    congr 2 <;> ext <;> simp [e]
  · refine ((LineExtensionBound.zero solo).mono nn).congr (fun _ _ => sub_eq_zero_of_eq ?_)
    congr 1; ext <;> simp [e]

lemma Run.Good.prim_duty (h : k.Good) (ha : a ∈ k.time.dom) (hf : LineExtensionBound k.sheet f A) :
    Duty h.ok {fun _ => (1, 0)} (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) A :=
  ⟨h.prim ha hf, by
    rintro _ rfl
    exact hf.congr fun _ hp => h.prim_tick ha hp hf⟩

end

/-! ## Small wave primitives -/

variable {w h e g : 𝓡} {B : ℝ} {F : 𝓡 → 𝓡}

/-- A sharp crest price through slim widths gives one with gain for its primitive. -/
lemma Crest.primitive (hf : Crest w h e g F A) (hk : k.Good) (ha : a ∈ k.time.dom)
    (fee : LineExtensionBound k.sheet (fun p => F p.1) A)
    (hi : ∀ t ∈ k.time.dom, ∀ v ∈ k.time.dir t, ‖v‖ ≤ ‖h‖) :
    LineExtensionBound k.sheet (fun p => intervalIntegral a p.1 F) (A * ‖h‖) :=
  Run.promote (mul_nonneg fee.nonneg (norm_nonneg _)) (hk.short.prim_ni ha fee.ni)
    (fun _ _ => (LineExtensionBound.const _ _).mono (hf.pulse ..)) fee
    (fun _ => hk.short.prim_deriv ha fee.ni)
    (fun _ ht _ hv => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hi _ ht _ hv) fee.nonneg)

variable [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]

/-- Integrating a wave against a `Timed` factor. Pay for the primitive of the wave
rather than for the wave itself, by integration by parts. -/
lemma Run.Good.parts (hk : k.Good) (ha : a ∈ k.time.dom)
    (ni : NearlyInternalOn F k.time.dom)
    (small : LineExtensionBound k.sheet (fun p => intervalIntegral a p.1 F) A)
    (vf : Timed k f B) :
    LineExtensionBound k.sheet
      (fun p => intervalIntegral a p.1 fun t => F t • f (t, p.2)) (A * B) := by
  refine (((small.smul vf.bill).sub (hk.prim ha (small.smul vf.rate))).mono
    (max_le le_rfl le_rfl)).congr ?_

  intro p hp
  have sub := hk.ord.uIcc_subset ha hp.1
  have row := k.row hp.2
  have n := ni.mono sub
  have eq := intervalIntegral_parts ((small.comp row).ni.mono sub) n ((vf.bill.comp row).ni.mono sub)
    ((vf.rate.comp row).ni.mono sub)
    (fun _ ht => hasDerivWithinAt_intervalIntegral ordConnected_uIcc n left_mem_uIcc ht)
    (fun t ht => (hk.tick (p := (t, p.2)) ⟨sub ht, hp.2⟩ vf.bill).hasDerivWithinAt)
  simp at eq
  dsimp only
  rw [eq, sub_sub_cancel]

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
