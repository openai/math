module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Germ
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Reduction
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Pulse
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Board.Repeat
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Fresh
import Mathlib.Tactic.Linarith

/-!
# Corner: tilt scalars

Associate a scalar germ to a tilt integer b. "Acts" is an explicit
formula on beams: multiply the center argument by any model for b
at a sufficiently large fixed exponent j. A model means an algebraic integer
whose appropriate power reduces to the Frobenius-adjusted tilt value mod p
everywhere on the probe spot.
Key order: j fixed before the probe approaches the germ.
Models then exist: can choose one center to match b
and then root in global integers with the required exponent depending on probe.
And a model for a higher j serves at the lower one (eventually).

Thus words acting by b determine a unique germ.
To construct a word, arrange one displacement and readout (for a large
enough j), then amplify. It also works nearby if standard time lift
is continuous. Computing sums, products and the jump formula amounts
to choosing a common high j and corresponding models.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Filter Topology
variable {p : ℕ} [Fact p.Prime] {D : ℝ} {x : Ray p}
open ScriptWord

private theorem wind_inv (j : ℤ) (b : TiltO p) :
    wind (-j) (wind j b) = b := by
  rw [wind,zpow_neg]
  exact RingEquiv.symm_apply_apply ..

private theorem wind_pow {j k : ℤ} (le : j ≤ k) (b : TiltO p) :
    wind (-k) b ^ (p^(k-j).toNat) = wind (-j) b := by
  suffices h : ∀ (n : ℕ), wind (-k) b ^ (p^n) = wind (n+-k) b by
    rw [h,Int.toNat_of_nonneg (sub_nonneg.mpr le),show k-j+-k = -j by omega]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,Nat.cast_add_one,add_comm (n:ℤ) 1,add_assoc]
    unfold wind
    rw [zpow_add _ 1,zpow_one]
    rfl

/-- At exponent j, β models b for the probe. -/
private def Models (x : Ray p) (j : ℤ) (T : Probe p) (b : TiltO p) (β : Intpt) : Prop :=
  ∀ v ∈ T.U, place v β ^ (p^exponent x j T) = ink (wind (-j) b)

private theorem lower {j k : ℤ} (le : j ≤ k) {T} (m : k ≤ scale x T)
    {b β} (h : Models x k T b β) : Models x j T b β := by
  have e : exponent x j T = exponent x k T + (k-j).toNat := by unfold exponent; omega
  intro v hv
  rw [e,pow_add,pow_mul,h v hv, ← map_pow, wind_pow le]

private theorem models (D : ℝ) (x : Ray p) (j) (b) :
    ∀ᶠ T in near D x, ∃ β, Models x j T b β := by
  obtain ⟨z,h⟩ := match_place x.face (wind (-j) b)
  obtain ⟨U,u,e⟩ := place_spot x.face z
  filter_upwards [near.spot D x u] with T k
  obtain ⟨β,r⟩ := raise_center (pow_pos (Fact.out : p.Prime).pos (exponent x j T)) z
  exact ⟨β,fun v hv => by rw [← map_pow,r,e v (k hv),h]⟩

/-- A word acting as the scalar on fine beams. -/
private def Acts (D : ℝ) (x : Ray p) (b : TiltO p) (a : ScriptWord p) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ T in near D x, ∀ β, Models x j T b β →
    ∀ s, T.Beam s → ∀ c, T.run a (s c) = s (c*β)

private def word (B : Board) (l : ℝ) (z : Intpt) : ScriptWord p :=
  B.amplify (pen B.i (.read z 1) * pen B.i (.put l 3))

private theorem act {j l z b} (B : Board)
    (fit : FitsMark B.i l 3)
    (left : l < beat j x)
    (right : beat j x < l + 2)
    (short : 3 < beat j x - D)
    (eq : place x.face z = ink (wind (-j) b)) :
    Acts D x b (word B l z) := by
  obtain ⟨U,u,e⟩ := place_spot x.face z
  filter_upwards [eventually_ge_atTop j] with k le
  filter_upwards [near.spot D x u,near.fresh D x B.i,large D x k,
    step D x j (l:=0) (w:=1) (l':=l) (r:=1) (by linarith only [left])
      (by linarith only [right]) short (by linarith only [short])]
    with T spot fresh scale step β model s h c
  refine B.amplify_run T fresh ?_ h
  intro v g low band
  simp only [map_mul,T.pen,Pens.run_read,Pens.run_put,Module.End.mul_apply]
  rw [T.jump g fresh B.fits fit band step (β:=β)]
  · exact T.W.j.read_fix z (low _)
  · intro v hv
    rw [e v (spot hv),eq]
    exact lower le scale model v hv

private theorem local_act (D : ℝ) (x : Ray p) (m) (b)
    {K} (c : ContinuousWithinAt Ray.t K x) :
    ∃ a ∈ uses p (Set.Ioi m), ∀ᶠ y in 𝓝[K] x, Acts D y b a := by
  obtain ⟨j,t⟩ : ∃ j, max (3+D) 1 < beat j x := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (max (3+D) 1 / x.h) (p_one p)
    exact ⟨n,by rw [beat,zpow_natCast]; exact (div_lt_iff₀ x.h_pos).mp h⟩
  obtain ⟨r,s⟩ := max_lt_iff.mp t
  let l := beat j x - 1
  have l0 := sub_nonneg.mpr s.le
  obtain ⟨n,hn⟩ := exists_nat_gt (l+3)
  obtain ⟨B,bm,ba⟩ := Board.fresh
    (Nat.cast_pos.mp (show (0:ℝ) < n by linarith only [hn,l0])) m
  have fit : FitsMark B.i l 3 := ⟨l0,by norm_num, ba.symm ▸ hn.le⟩
  obtain ⟨z,h⟩ := match_place x.face (wind (-j) b)
  obtain ⟨U,u,e⟩ := place_spot x.face z
  have k := pen_mem (p:=p) (s:=Set.Ioi m) bm
  refine ⟨word B l z,B.amplify_mem bm (mul_mem (k _) (k _)),?_⟩
  have q : Tendsto (beat j) (𝓝[K] x) (𝓝 (beat j x)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp c.tendsto.neg).const_mul _
  obtain ⟨q₁,q₂⟩ := tendsto_order.mp q
  filter_upwards [q₁ _ r,q₁ l (by unfold l; linarith only),
    q₂ (l+2) (by unfold l; linarith only),
    (eventually_face u).filter_mono nhdsWithin_le_nhds] with y yr lo hi yu
  exact act B fit lo hi (by linarith only [yr]) ((e _ yu).trans h)

private theorem exists_act (D : ℝ) (x : Ray p) (b) : ∃ a, Acts D x b a := by
  obtain ⟨a,_,h⟩ := local_act D x 0 b (K:={x}) (by simp)
  exact ⟨a,h.self_of_nhdsWithin rfl⟩

private def cmd (D : ℝ) (x : Ray p) (b) := (exists_act D x b).choose

private theorem works (D : ℝ) (x : Ray p) (b) :
    Acts D x b (cmd D x b) := (exists_act D x b).choose_spec

def scalar (D : ℝ) (x : Ray p) : TiltO p →+* (patch D).germ x where
  toFun b := germ D x (cmd D x b)
  map_one' := by
    obtain ⟨j,h⟩ := (works D x 1).exists
    rw [← map_one (germ D x), germ_eq]
    filter_upwards [h] with T k s u c
    rw [k 1 (fun _ _ => by simp) _ u,map_one,mul_one]; rfl
  map_zero' := by
    obtain ⟨j,h⟩ := (works D x 0).exists
    rw [← map_zero (germ D x), germ_eq]
    filter_upwards [h] with T k s u c
    have m : Models x j T 0 0 := fun _ _ => by
      rw [map_zero,map_zero,map_zero,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    rw [k 0 m _ u,mul_zero,u.zero,map_zero]; rfl
  map_add' a b := by
    obtain ⟨j,r,s,t⟩ := ((works D x a).and ((works D x b).and (works D x (a+b)))).exists
    rw [← map_add,germ_eq]
    filter_upwards [r,s,t,models D x j a,models D x j b] with T r s t h k v u c
    obtain ⟨α,h⟩ := h
    obtain ⟨β,k⟩ := k
    have m : Models x j T (a+b) (α+β) := fun w hw => by
      rw [map_add,mod_pow_add,h w hw,k w hw,map_add,map_add]
    rw [t _ m _ u,map_add,LinearMap.add_apply,r _ h _ u,s _ k _ u,mul_add,u.add]
  map_mul' a b := by
    obtain ⟨j,r,s,t⟩ := ((works D x a).and ((works D x b).and (works D x (a*b)))).exists
    rw [← map_mul,germ_eq]
    filter_upwards [r,s,t,models D x j a,models D x j b] with T r s t h k v u c
    obtain ⟨α,h⟩ := h
    obtain ⟨β,k⟩ := k
    have m : Models x j T (a*b) (α*β) := fun w hw => by
      rw [map_mul,mul_pow,h w hw,k w hw,map_mul,map_mul]
    rw [t _ m _ u,map_mul,Module.End.mul_apply,s _ k _ u,r _ h _ u,mul_assoc,mul_comm α β]

private theorem germ_of_acts {b a} (h : Acts D x b a) :
    germ D x a = scalar D x b := by
  obtain ⟨j,h,k⟩ := (h.and (works D x b)).exists
  apply (germ_eq (b:=cmd D x b)).mpr
  filter_upwards [h,k,models D x j b] with T h k m s u c
  obtain ⟨_,m⟩ := m
  rw [h _ m _ u,k _ m _ u]

theorem persists {E a b} (le : D ≤ E) (h : germ E x a = scalar E x b) :
    germ D x a = scalar D x b :=
  (germ_persist (b:=cmd E x b) le h).trans (germ_of_acts ((works E x b).mono
    (fun _ k => k.filter_mono (near.mono le))))

theorem localize (D : ℝ) (x : Ray p) (m) (b) {K} (c : ContinuousWithinAt Ray.t K x) :
    ∃ a ∈ uses p (Set.Ioi m), ∀ᶠ y in 𝓝[K] x, germ D y a = scalar D y b := by
  obtain ⟨a,u,h⟩ := local_act D x m b c
  exact ⟨a,u,h.mono (fun _ => germ_of_acts)⟩

theorem jump (J : JumpData p) (g : J.Good D x) :
    germ D x (J.left pen) = scalar D x J.value * germ D x (J.right pen) := by
  obtain ⟨j,k,le⟩ := ((works D x J.value).and (eventually_ge_atTop J.j)).exists
  obtain ⟨U,u,e⟩ := place_spot x.face J.z
  change _ = germ D x (cmd D x J.value) * _
  rw [← map_mul,germ_eq]
  filter_upwards [k,models D x j J.value,large D x j,near.spot D x u,near.fresh D x J.i,
    step D x J.j g.start g.finish g.short g.read]
    with T k m t spot fr step s h c
  obtain ⟨β,m⟩ := m
  have z (v) (hv : v ∈ T.U) :
      place v β ^ (p^exponent x J.j T) = place v J.z := by
    rw [lower le t m v hv,e v (spot hv), contact.mpr g.close,
      JumpData.value,wind_inv]
  have a := h.map (T.W.clip fr J.l (J.l+J.w))
  have b := a.map (T.W.read fr J.z J.r)
  rw [map_mul,J.map_left,J.map_right]
  simp only [T.pen]
  exact (T.jump a fr J.fits J.fits' (fun _ => (T.W.j.cut _).band
    (le_add_of_nonneg_right J.fits.2.1) _) step z c).trans (k β m _ b c).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
