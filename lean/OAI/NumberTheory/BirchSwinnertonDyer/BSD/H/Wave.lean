module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Side
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Zoom.Zoom

/-!
# Persistence and vanishing on the desk spectrum

* An actual receding copy gives exact vanishing on any cell violating the
  corresponding linear inequality with a margin.
* Exact vanishing and branch tags persist through continuations,
  on any cell with bounded horizontal coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open scoped RealInnerProductSpace

variable {U V : Cell} {e : Axis}

def Cell.AxBound (U : Cell) (e : Axis) : Prop :=
  ∃ b, ∀ q ∈ U, |horizontal e q| ≤ b

lemma Cell.AxBound.mono (h : U.AxBound e) (le : V ≤ U) : V.AxBound e :=
  h.imp fun _ g q hq => g q (le hq)

lemma Cell.AxBound.dilate (h : U.AxBound e) {s : ℝ} (hs : s ≠ 0) :
    (U.dilate s).AxBound e := by
  obtain ⟨b,g⟩ := h
  refine ⟨|s| * b, fun q hq => ?_⟩
  rw [← smul_inv_smul₀ hs q, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (g _ hq) (abs_nonneg _)

lemma Cell.axBound_band {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Cell.band e a b).AxBound e := by
  refine ⟨max (-a) b, fun q hq => ?_⟩
  obtain ⟨lo,hi⟩ := (Cell.mem_band ha hb).mp hq
  exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans lo.le, hi.le.trans (le_max_right ..)⟩

lemma Band.axBound (I : Band) (e : Axis) : (I.cell e).AxBound e :=
  Cell.axBound_band I.pos.ne' I.pos_b.ne'

open NumberField
variable {K : Type} [Field K] [NumberField K]

namespace Listener

variable {p : Nat.Primes} {Z : BandAlg (CPlus p)} (l : Listener A Z) (P : Page) (U : Cell)

lemma font_zero_iff (x : A → Ink p) :
    Z.fontProj P U (l.font x) = 0 ↔
    ∀ j : ℤ, Z.pr.proj P (U.dilate ((p:ℝ)^j)) (l (fun a => Font.ghost j (x a))) = 0 := by
  simp_rw [← ghost_font, ← BandAlg.ghost_fontProj]
  refine ⟨fun h => by simp [h], fun h => Font.ext_ghost fun j => by rw [h, map_zero]⟩

lemma twist_zero_iff (x : A → Twist (Ink p) K) :
    Z.twistProj P U (l.twist x) = 0 ↔
    ∀ (j : ℤ) (σ : K →+* CPlus p),
      Z.pr.proj P (U.dilate ((p:ℝ)^j)) (l (fun a => Twist.eval j σ (x a))) = 0 := by
  simp_rw [← eval_twist, ← BandAlg.eval_twistProj]
  refine ⟨fun h => by simp [h], fun h => Twist.ext_eval fun j σ => by rw [h, map_zero]⟩

end Listener

lemma ClosedTest.zero_proj {k : Type} [NontriviallyNormedField k]
    (P : Page) (U : Cell) (x : A → k) :
    ClosedTest (fun {Z : BandAlg k} (l : Listener A Z) => Z.pr.proj P U (l x) = 0) :=
  (ClosedTest.eq (.proj P U (.atom x)) (.const 0)).congr fun _ => by simp

namespace Stock
variable {X Y : Stock F A} {v : FPlace F} {P : Page} {d : Plane}

section
variable (X) (v)

lemma font_congr {f g : A → Ink v.p} (h : X.values.EqOn f g) :
    (X.mic v).font f = (X.mic v).font g := by
  rw [mic, Zoom.mic_font, Zoom.mic_font]
  exact congrArg _ (funext fun l => h (X.sym_mem l))

lemma twist_congr {f g : A → Twist (Ink v.p) K} (h : X.values.EqOn f g) :
    (X.mic v).twist f = (X.mic v).twist g := by
  rw [mic, Zoom.mic_twist, Zoom.mic_twist]
  exact congrArg _ (funext fun l => h (X.sym_mem l))

lemma readZ_congr {f g : A → ℤ} (h : X.values.EqOn f g) :
    (X.mic v).readZ f = (X.mic v).readZ g := by
  rw [mic, Zoom.mic_readZ, Zoom.mic_readZ]
  exact congrArg _ (funext fun l => h (X.sym_mem l))

lemma readK_congr {f g : A → 𝓞 K} (h : X.values.EqOn f g) :
    (X.mic v).readK f = (X.mic v).readK g := by
  rw [mic, Zoom.mic_readK, Zoom.mic_readK]
  exact congrArg _ (funext fun l => h (X.sym_mem l))

end

/-! ## Actual receding copies -/

lemma Also.page {z : Base} (h : X.Also z) (P : Page) : X.Witness P (Base.plane z) := by
  simpa only [Also, Witness, ← map_smul, Pages.place_ofBase] using h

/-- Explicit horizontal negative witness. -/
lemma Ready.neg (h : X.Ready e) (P : Page) : X.Witness P (-Base.plane e.val) := by
  rw [← map_neg]
  exact h.behind.page P

namespace Witness
variable (h : X.Witness P d) {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫)

include h hδ margin

private lemma vanish {s : ℝ} (hs : 0 < s) (x : A → CPlus v.p) :
    (X.alg v).pr.proj P (U.dilate s) (X.mic v x) = 0 := by
  refine h.zero (mul_pos hs hδ) (fun q hq => ?_) x
  rw [← smul_inv_smul₀ hs.ne' q, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (margin _ hq) hs.le

lemma zero_font (x : A → Ink v.p) :
    (X.alg v).fontProj P U ((X.mic v).font x) = 0 :=
  (Listener.font_zero_iff ..).mpr fun _ => vanish h hδ margin (Ink.pz_pos ..) _

lemma zero_twist (x : A → Twist (Ink v.p) K) :
    (X.alg v).twistProj P U ((X.mic v).twist x) = 0 :=
  (Listener.twist_zero_iff ..).mpr fun _ _ => vanish h hδ margin (Ink.pz_pos ..) _

lemma zero_readZ (x : A → ℤ) :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 :=
  zero_font h hδ margin (fun a => x a)

lemma zero_readK (x : A → 𝓞 K) :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 :=
  zero_twist h hδ margin (fun a => Twist.inc _ (x a))

end Witness

/-! ## Persistence -/

lemma mobile {T : MicTest (CPlus v.p) A} (hb : U.AxBound e)
    (collar : ∀ {Z Z' Z'' : BandAlg (CPlus v.p)}
      {l : Listener A Z} {l' : Listener A Z'} {l'' : Listener A Z''} {d s b},
      Listener.Moves d l l' → Listener.Moves s l'' l' →
      (∀ q ∈ U, ⟪d+s,q⟫ ≤ b) → T l → T l') :
    Mobile e T := by
  obtain ⟨b,hb⟩ := hb
  intro Λ _ _ r sym d a live src side tar
  let v' := d + a • e.val
  refine collar (b := |-a| * b)
    (live.moves (d := d) src tar (.of_forall fun _ => (neg_add_cancel d).symm))
    (live.moves (d := -v') side tar (.of_forall fun _ => (add_neg_cancel v').symm)) ?_

  intro q hq
  rw [← map_add, show d + -v' = -a • e.val from by dsimp [v']; rw [neg_smul]; abel,
    map_smul, real_inner_smul_left, ← horizontal_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb q hq) (abs_nonneg _)

namespace Continues
variable (h : X.Continues e Y) (hb : U.AxBound e)

include h hb

lemma zero {x : A → CPlus v.p} :
    (X.alg v).pr.proj P U (X.mic v x) = 0 →
    (Y.alg v).pr.proj P U (Y.mic v x) = 0 :=
  h.transfer (.zero_proj P U x) (mobile hb fun s => s.zero_collar)

lemma zero_font {x : A → Ink v.p} :
    (X.alg v).fontProj P U ((X.mic v).font x) = 0 →
    (Y.alg v).fontProj P U ((Y.mic v).font x) = 0 := by
  rw [Listener.font_zero_iff, Listener.font_zero_iff]
  exact fun g j => h.zero (hb.dilate (Ink.pz_pos _ j).ne') (g j)

lemma zero_twist {x : A → Twist (Ink v.p) K} :
    (X.alg v).twistProj P U ((X.mic v).twist x) = 0 →
    (Y.alg v).twistProj P U ((Y.mic v).twist x) = 0 := by
  rw [Listener.twist_zero_iff, Listener.twist_zero_iff]
  exact fun g j σ => h.zero (hb.dilate (Ink.pz_pos _ j).ne') (g j σ)

lemma zero_readZ {x : A → ℤ} :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 →
    (Y.alg v).fontProj P U ((Y.mic v).readZ x) = 0 := by
  rw [Listener.readZ_eq, Listener.readZ_eq]
  exact h.zero_font hb

lemma zero_readK {x : A → 𝓞 K} :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 →
    (Y.alg v).twistProj P U ((Y.mic v).readK x) = 0 := by
  rw [Listener.readK_eq, Listener.readK_eq]
  exact h.zero_twist hb

variable {j : ℤ} {σ : K →+* CPlus v.p} {m : ℕ}

lemma tag {x : A → Twist (Ink v.p) K} :
    Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).twist x)) →
    Twist.Tag j σ m ((Y.alg v).twistProj P U ((Y.mic v).twist x)) :=
  h.transfer (.tag x P U j σ m) (mobile hb fun s => s.tag_collar)

lemma tag_readK {x : A → 𝓞 K} :
    Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).readK x)) →
    Twist.Tag j σ m ((Y.alg v).twistProj P U ((Y.mic v).readK x)) := by
  rw [Listener.readK_eq, Listener.readK_eq]
  exact h.tag hb

end Continues

namespace Shade
variable (h : X.Shade e P d) (hb : U.AxBound e)
  {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫)

include h hb hδ margin

lemma zero (x : A → CPlus v.p) :
    (X.alg v).pr.proj P U (X.mic v x) = 0 := by
  obtain ⟨_,a,p⟩ := h
  exact p.zero hb (a.zero hδ margin x)

lemma zero_font (x : A → Ink v.p) :
    (X.alg v).fontProj P U ((X.mic v).font x) = 0 := by
  obtain ⟨_,a,p⟩ := h
  exact p.zero_font hb (a.zero_font hδ margin x)

lemma zero_twist (x : A → Twist (Ink v.p) K) :
    (X.alg v).twistProj P U ((X.mic v).twist x) = 0 := by
  obtain ⟨_,a,p⟩ := h
  exact p.zero_twist hb (a.zero_twist hδ margin x)

lemma zero_readZ (x : A → ℤ) :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 := by
  obtain ⟨_,a,p⟩ := h
  exact p.zero_readZ hb (a.zero_readZ hδ margin x)

lemma zero_readK (x : A → 𝓞 K) :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 := by
  obtain ⟨_,a,p⟩ := h
  exact p.zero_readK hb (a.zero_readK hδ margin x)

end Shade
/-! ## Examples/conveniences for individual signals -/

lemma Witness.readZ {x : A → ℤ} (h : (X.map x).Witness P d)
    {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫) :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 := by
  simpa using! h.zero_readZ (v := v) hδ margin id

lemma Witness.readK {x : A → 𝓞 K} (h : (X.map x).Witness P d)
    {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫) :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 := by
  simpa using! h.zero_readK (v := v) hδ margin id

lemma Also.readK {x : A → 𝓞 K} (h : (X.map x).Also e.val) (I : Band) :
    (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x) = 0 :=
  (h.page P).readK I.pos (fun _ g => (Band.mem_cell.mp g).1.le)

lemma Shade.readZ {x : A → ℤ} (h : (X.map x).Shade e P d)
    (hb : U.AxBound e)
    {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫) :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 := by
  simpa using! h.zero_readZ (v := v) hb hδ margin id

lemma Shade.readK {x : A → 𝓞 K} (h : (X.map x).Shade e P d)
    (hb : U.AxBound e)
    {δ : ℝ} (hδ : 0 < δ) (margin : ∀ q ∈ U, δ ≤ ⟪d,q⟫) :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 := by
  simpa using! h.zero_readK (v := v) hb hδ margin id

variable {Z : Stock F B}

lemma Continues.readZ {x : A → ℤ} {z : B → ℤ}
    (h : (X.map x).Continues e (Z.map z)) (hb : U.AxBound e) :
    (X.alg v).fontProj P U ((X.mic v).readZ x) = 0 →
    (Z.alg v).fontProj P U ((Z.mic v).readZ z) = 0 := by
  simpa using! h.zero_readZ (v := v) (P := P) (x := id) hb

lemma Continues.readK {x : A → 𝓞 K} {z : B → 𝓞 K}
    (h : (X.map x).Continues e (Z.map z)) (hb : U.AxBound e) :
    (X.alg v).twistProj P U ((X.mic v).readK x) = 0 →
    (Z.alg v).twistProj P U ((Z.mic v).readK z) = 0 := by
  simpa using! h.zero_readK (v := v) (P := P) (x := id) hb

lemma Continues.signal_tag {x : A → 𝓞 K} {z : B → 𝓞 K}
    {j : ℤ} {σ : K →+* CPlus v.p} {m : ℕ}
    (h : (X.map x).Continues e (Z.map z)) (hb : U.AxBound e) :
    Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).readK x)) →
    Twist.Tag j σ m ((Z.alg v).twistProj P U ((Z.mic v).readK z)) := by
  simpa using! h.tag_readK (v := v) (P := P) (j := j) (σ := σ) (m := m) (x := id) hb

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
