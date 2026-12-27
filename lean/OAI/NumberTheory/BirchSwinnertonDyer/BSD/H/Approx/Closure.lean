module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Four.Four

/-!
# Generation under tensor, dilation, cheap actions

Implement the main family `Families` of generating rays/clusters of rays.
It consists of two independent conditions on the left factors: local fitting
and pressure certification. Basic generators from matrix rays are also
established here. The other needed rays (tapes) will require further work.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Row MeasureTheory
open BSD.P2.Count (Scale)
open scoped NumberField NNReal Packet

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {σ : Scale} {s : Finset (FPlace F)}
  {R R' : Shape Tick} {Λ : Type} [Fintype Λ]
variable {k : Shot} {j : ℝ} {Q : Packet.Frame}

variable {c : ℝ≥0} {p q : ℝ}

/-- To build a ticket from a world certificate on the row alphabet, or any
equivalent alphabet. `L` and `S` should be the rotated observations placed as
specified, including the shift by `side`. -/
def EmitsTape (σ : Scale) (j : ℝ) (Q : Packet.Frame) (d : ℝ≥0)
    (e : ∀ t, row k R t ≃ Λ) (b : Wagon s R) (L : World s Λ) : Prop :=
  ∀ (v : s) (i : DeskIx), ∃ p,
    Factor.map (place Q (side σ k j Q) d) (b (d*horizon j) v ⟨k,i.2⟩) =
      Factor.pull (e i.2) (L v i) * Factor.cash p

lemma EmitsTape.emits {e : ∀ t, row k R t ≃ Λ}
    {b : Wagon s R} {L : World s Λ}
    (h : EmitsTape σ j Q c e b L) :
    Emits σ k j Q c b (.wire F _ _ (fun t => (e t).symm)) L := by
  intro v i
  rw [CapBlock.wrap_wire]
  exact h v i

lemma Ticket.tape [Nonempty Λ] (e : ∀ t, row k R t ≃ Λ)
    {b : Wagon s R} {L S : World s Λ}
    (h : World.Cert (side σ k j Q) c L S p)
    (l : EmitsTape σ j Q c e b L)
    (r : EmitsTape σ j Q (short j) e b S) :
    Ticket σ k j Q c b p :=
  ⟨_,_,inferInstance,_,_,_,p,(add_zero p).le,l.emits,r.emits,h⟩

/-- To build a ticket from a pure cap block (on the Unit alphabet). -/
lemma Ticket.matrix (σ : Scale) (s : Finset (FPlace F))
    {e : Coords R R' (𝓞 F)} {f : Score R'} {ξ : ℝ}
    (ne : ∀ i, Nonempty (R' i))
    (gauge : GCap (U σ k) j (e.mat.pull (Tick.mk k)).blank
      (fun t i => ξ * f ⟨k,t⟩ i) p) :
    Ticket σ k j Q c ((Wagon.chart σ s e f).dil ξ) p := by
  let : ∀ t, Nonempty (row k R' t) := fun _ => ne _
  let G := CapBlock.blank (post_split k e) gauge
  suffices h : ∀ d, Emits σ k j Q d ((Wagon.chart σ s e f).dil ξ) G 1 from
    ⟨_,_,inferInstance,G,1,1,0,(zero_add p).le,h _,h _,(World.Link.unit ..).cert⟩
  intro d v i
  refine ⟨0, ?_⟩
  rw [Factor.cash_zero,mul_one,Wagon.dil,Wagon.chart,Factor.map_of,
    Layout.map_leg, place_origin]
  change _ = G.wrap _ _ _ _ 1
  rw [CapBlock.wrap_one]
  refine Factor.of_congr (congrArg (Layout.leg _) (funext fun c => ?_)) (fun _ _ => rfl)
  dsimp [horizon,G,CapBlock.blank]
  ring

lemma Pass.of_constant (σ : Scale) (b : Wagon s R) (p : ℝ)
    (h : ∀ ξ > (0:ℝ), ∀ c : ℝ≥0, 0 < (c:ℝ) → ∀ ε > (0:ℝ),
      ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
        ∃ q, j / U σ k * q ≤ ξ*p + ε ∧ ∀ Q, Ticket σ k j Q c (b.dil ξ) q) :
    Pass σ b p := by
  intro ξ hξ c hc ε he
  filter_upwards [h ξ hξ c hc ε he] with j h
  filter_upwards [h] with k h
  obtain ⟨q,r,h⟩ := h
  exact ⟨_,integrable_const q,by simpa,h⟩

lemma Pass.cheap (σ : Scale) (s : Finset (FPlace F)) (e : Coords R R' (𝓞 F))
    (f : Score R') (ne : ∀ i, Nonempty (R' i)) (cheap : e.Small) :
    Pass σ (.chart σ s e f) 0 := by
  refine .of_constant _ _ _ fun ξ _ c _ ε he => .of_forall fun j => .of_forall fun k =>
    ⟨0, by simpa using he.le, fun Q => .matrix σ s ne (GCap.cheap _ _ _ ?_)⟩
  obtain ⟨K,h⟩ := post_bound k cheap
  refine ⟨K, fun t i r v => (h t i v).trans' ?_⟩
  exact Finset.single_le_sum (fun l _ => v.abs.nonneg (e.mat.pull (Tick.mk k) t i l)) (Finset.mem_univ r.2)

lemma Pass.four (σ : Scale) (s : Finset (FPlace F)) {D B : Shape Tick}
    (e : Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
    {b : ℝ} (hb : 0 ≤ b) (ne : ∀ i, Nonempty ((D+(B+D)) i))
    (dim : ∀ i, B.card i = 2 * D.card i)
    (lead : ∀ᶠ i in (tick σ).toFilter,
      ∃ a, Four.Lead (i.t * U σ i.toShot * b) (e.dual.mat i) a) :
    Pass σ (.chart σ s e.dual (-((Score.const D 1).concat 0))) (b/4) := by
  apply Pass.of_constant
  intro ξ hx c _ ε he
  have h : ξ*b/4 < ξ*(b/4)+ε := by linarith
  filter_upwards [eventually_gt_atTop 0,
    Four.eventually_gCap F hx.le hb h] with j hj g
  change ∀ᶠ k in (shot σ).toFilter, ∀ᶠ t : Temp in uTemp.toFilter,
    ∃ a, Four.Lead (t * U σ k * b) (e.dual.mat ⟨k,t⟩) a at lead
  filter_upwards [lead] with k lead
  specialize g _ (U_pos σ k) (row k D) (row k B)
    (e.dual.mat.pull (Tick.mk k)) (fun t => dim _) lead
  refine ⟨U σ k / j * (ξ * (b/4) + ε), ?_, fun Q => .matrix σ s ne ?_⟩
  swap
  · convert! g using 1
    funext t i; cases i
    · change ξ * -1 = -ξ; ring
    · change ξ * -0 = 0; ring
  · apply le_of_eq
    have := U_pos σ k
    field_simp

lemma chart_mul_dual (σ : Scale) (s : Finset (FPlace F)) {D : Shape Tick}
    (d : Coords R R' (𝓞 F)) (e : Coords R' D (𝓞 F)) (f : Score D) :
    Wagon.chart σ s (d.mul e).dual f =
      (Wagon.chart σ s e.dual f).act d.dual.mat := by
  funext t v i
  rw [Wagon.act,Scroll.act_apply,Wagon.chart,Wagon.chart,Factor.matmul_of,
    Coords.mat_dual,Coords.mat_dual,Coords.mat_dual,Coords.inv_mul,
    Mat.tr_mm,Mat.map_mm]
  rfl

open CategoryTheory MonoidalCategory H2

variable {m : Menu Tick} {X Y : m.rig (𝓞 F)}
  {x x' : Trail σ s X} {y : Trail σ s Y}

/-- Generating family predicate on a ray. -/
def Families (x : Trail σ s X) (p : ℝ) : Prop :=
  ∃ b, Fit x b ∧ Pass σ b p

namespace Families

theorem congr (h : Families x p) (e : x.Agree x') : Families x' p := by
  obtain ⟨_,h,k⟩ := h; exact ⟨_,h.congr e,k⟩

theorem mono (h : Families x p) (e : p ≤ q) : Families x q := by
  obtain ⟨_,h,k⟩ := h; exact ⟨_,h,k.mono e⟩

theorem tensor (h : Families x p) (k : Families y q) :
    Families (x.tensor y) (p+q) := by
  obtain ⟨_,h,i⟩ := h; obtain ⟨_,k,j⟩ := k
  exact ⟨_,h.tensor k,i.pair j⟩

theorem sym (h : Families x p) (e : X ≅ Y) : Families (x.sym e) p := by
  obtain ⟨_,h,i⟩ := h
  have j := i.post (Coords.Small.iso e).dual
  rw [Coords.mat_dual,Coords.inv_iso] at j
  exact ⟨_,h.sym e,j⟩

theorem dil (h : Families x p) {c : ℝ} (hc : 0 < c) : Families (x.dil c) (c*p) := by
  obtain ⟨_,h,k⟩ := h; exact ⟨_,h.dil hc,k.dil hc⟩

omit [Places F] in
private lemma ne (e : Coords X.shape R (𝓞 F)) (i : Tick) : Nonempty (R i) := by
  have h := Reg.pos X i
  rw [e.card] at h
  exact Fintype.card_pos_iff.mp h

theorem tester (h : Tester x) : Families x 0 := by
  obtain ⟨R,e,f,h,g⟩ := h
  exact ⟨_,(Fit.basis e f).congr g.symm,Pass.cheap _ _ _ _ (ne e) h.dual⟩

theorem straight (h : Families x p) : x.Straight := by
  obtain ⟨_,h,_⟩ := h; exact h.straight

theorem bounded (h : Families x p) :
    ∃ C : ℝ, ∀ᶠ n in σ.f, ∀ v r, dist (x v ⟨n,r⟩ 1) 0 ≤ C := by
  obtain ⟨_,h,_⟩ := h; exact h.bounded

theorem tight (h : Families x p) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in σ.f, ∀ v r,
      dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t) ≤ ε := by
  obtain ⟨_,h,_⟩ := h; exact h.tight ht he

theorem follows (h : Families x p) (small : Slow X.shape) (k : Tester x') :
    Follows x x' p := by
  obtain ⟨_,h,i⟩ := h
  exact h.follows k fun _ => i.transfer small

theorem four (σ : Scale) (s : Finset (FPlace F)) (X : m.rig (𝓞 F)) {D B : Shape Tick}
    (d : Coords X.shape (D+(B+D)) (𝓞 F))
    (e : Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
    {b : ℝ} (hb : 0 ≤ b)
    (hd : d.Small)
    (dim : ∀ i, B.card i = 2 * D.card i)
    (lead : ∀ᶠ i in (tick σ).toFilter,
      ∃ a, Four.Lead (i.t * U σ i.toShot * b) (e.dual.mat i) a) :
    Families (.basis σ s X (d.mul e) ((Score.const D 1).concat 0)) (b/4) := by
  refine ⟨_, Fit.basis _ _, ?_⟩
  rw [chart_mul_dual]
  exact (Pass.four σ s e hb (ne d) dim lead).post hd.dual

end Families
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
