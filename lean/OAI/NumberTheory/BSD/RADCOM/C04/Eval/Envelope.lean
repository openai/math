module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.State
public import Mathlib.Analysis.Convex.KreinMilman
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EpiKernel

/-!
# Extremal states cross: the envelope construction

We treat proportionality of dominated ray elements as characterization
of an extreme state (one implication used and proved separately).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {v : W.Place} {s : ℝ}
variable {A B C D X Y Z : W.C.Ob} {L : W.C.Ob → ℝ}

theorem tail_cover (v : W.Place) (s) (Y) :
    ∃ d, (d :ₒ v.shift (-s) Y ⟶ tail v s Y) ∧ d.Epi ∧
      Y.incl (v.power s Y) ⊚ d = v.incoming s Y := by
  have eq : (v.incoming s Y).im = (Y.incl (v.power s Y)).im :=
    (im_incl (v.power_le ..)).symm
  exact ⟨_, by unfold tail; wt, epi_into (by wt) (by wt) eq,
    comp_into (by wt) (by wt) eq.le⟩

section Defect
variable {i j p q d : W.C.Arr}

/-- If `j` is a bundle subobject containing the power, kernel of
`j * T` is killed by the projection `d : T → tail Y` (where
`T` is shifted `Y`). -/
private theorem bundle_defect (hj : j :ₒ C ⟶ B) (mj : j.Mono)
    (hc : W.Bundle C) (pow : v.power s B ≤ j.im)
    (hd : d :ₒ v.shift (-s) Y ⟶ tail v s Y)
    (comp : Y.incl (v.power s Y) ⊚ d = v.incoming s Y) :
    (j * (v.shift (-s) Y).id).ker ≤ (C.id * d).ker := by
  let g := (v.incoming s B).into j
  have cg : j ⊚ g = v.incoming s B := comp_into mj (by wt) pow
  have fac : v.incoming s C = g ⊚ v.shiftArr (-s) j := by
    apply mj.cancel (by wt) (by wt)
    rw [← comp_assoc, cg, v.incoming_nat s hj]
  unfold tail at hd
  have ker : (C.id * v.incoming s Y).ker = (C.id * d).ker := by
    rwₒ [← comp, id_mul_comp]
    exact (hc.flat.mono_id_mul (by wt)).ker_comp (by wt)
  rwₒ [← ker, ← mul_incoming, incoming_mul, fac, comp_mul_id, ← shiftArr_mul,
    mul_shiftArr, shiftArr_id]
  exact ker_le_ker_comp _ _

omit [W.Strict] in
private theorem pullback_ker (hj : j :ₒ C ⟶ B) (hi : i :ₒ A ⟶ X)
    (hp : p :ₒ B ⟶ X) (hq : q :ₒ C ⟶ A) (ep : p.Epi) (eq : q.Epi)
    (comm : p ⊚ j = i ⊚ q) (ker : j.map q.ker = p.ker)
    (T : W.C.Ob) :
    (i * T.id).ker = (q * T.id).map (j * T.id).ker := by
  have mk : (j * T.id).map (q * T.id).ker = (p * T.id).ker := by
    rwₒ [eq.ker_mul_id_rect, ep.ker_mul_id_rect, map_mul_id, ker]

  have le : (i * T.id).ker ≤ (q * T.id).tgt.full := by wt
  rwₒ [← (eq.mul (epi_id T)).map_comap le, ← ker_comp, ← comp_mul_id, ← comm,
    comp_mul_id, ker_comp, ← mk, comap_map, inf_of_le_left, map_sup, map_ker, sup_bot_eq]

/-- Descend the defect bound to a subobject of an arbitrary killed
object via bundle cover. -/
theorem defect (hi : i :ₒ A ⟶ X) (mi : i.Mono) (hx : v.Killed s X)
    (hd : d :ₒ v.shift (-s) Y ⟶ tail v s Y) (ed : d.Epi)
    (comp : Y.incl (v.power s Y) ⊚ d = v.incoming s Y) :
    (i * (v.shift (-s) Y).id).ker ≤ (A.id * d).ker := by
  obtain ⟨p,t,b,ep⟩ := W.exists_cover X
  let j := p.src.incl (p.comap i.im)
  let q := (p ⊚ j).into i
  have hj := incl_on p.src (p.comap i.im)
  have hq : q :ₒ (p.src.sub (p.comap i.im)) ⟶ A := by wt
  have ij : j.im = p.comap i.im := im_incl (by wt)
  have le : p.ker ≤ j.im := ij ▸ p.ker_le_comap _
  have pow := (hx.le_ker (f := p) ⟨rfl,t⟩).trans le
  have pj : (p ⊚ j).im = i.im := by
    rwₒ [im_comp, ij, ep.map_comap]
  have eq : q.Epi := epi_into mi (by wt) pj
  have comm : p ⊚ j = i ⊚ q := (comp_into mi (by wt) pj.le).symm
  have ker : j.map q.ker = p.ker := by
    rwₒ [← mi.ker_comp (show q.tgt = i.src by wt), ← comm, ker_comp,
      map_comap_of_le le]

  rw [pullback_ker (j := j) hj hi ⟨rfl,t⟩ hq ep eq comm ker]
  refine ((q * _).map_mono (bundle_defect (j := j) hj (by wt)
    (by wt) pow hd comp)).trans ?_
  rwₒ [ed.ker_id_mul_rect, ed.ker_id_mul_rect, map_mul_id,
    map_full hq.src, eq.im, hq.tgt]

omit [W.Strict] in
private theorem arr_le {f g : W.C.Arr} (L : W.C.LocLen)
    (eq : f.src = g.src) (ker : g.ker ≤ f.ker) (hx : L.Local f.src.full) :
    L.arr f ≤ L.arr g := by
  have a := L.arr_add_ker f hx
  have b := L.arr_add_ker g (eq ▸ hx)
  rw [← eq] at b
  linarith [L.mono (hx.of_le (by wt)) ker]

theorem defect_bound (h : Ray v L) (ses : SES A X B)
    (hx : v.Killed s X) (Y) :
    L (A * tail v s Y) ≤ L (X * Y) - L (B * Y) := by
  have lx := hx.isLocal
  have la := ses.left lx
  have lb := ses.right lx
  obtain ⟨d,hd,ed,comp⟩ := tail_cover v s Y
  obtain ⟨i,p,hi,hp,he⟩ := ses
  let T := v.shift (-s) Y
  have a : L (A * tail v s Y) ≤ h.loc.arr (i*T.id) := by
    have lf : v.Local (A.id * d).src := by
      rw [src_mul, src_id]
      exact la.mul_right _
    have lt : (A.id * d).tgt = A * tail v s Y := by wt
    have epi : (A.id * d).Epi := (epi_id A).mul ed
    rw [← h.obj (la.mul_right _), ← lt, ← h.loc.arr_of_epi epi]
    exact arr_le _ (by wt) (defect hi he.mono hx hd ed comp) (h.loc_local lf)

  have b : h.loc.arr (i*T.id) + L (B*T) = L (X*T) :=
    h.add_exact (by wt) (he.toExact.mul_id_of_epi he.epi T)
      (he.epi.mul (epi_id T)) (lx.mul_right T)
  rw [← h.shift (lx.mul_right Y) (-s), ← h.shift (lb.mul_right Y) (-s),
    mul_shift, mul_shift, ← b, add_sub_cancel_right]
  exact a

end Defect

/-- Derivations of lower bounds on the additive, bundle-respecting
envelope of `X ↦ L (X * Z)`. Besides binary filtrations we allow
descent from bundle multiples. -/
inductive Bound (L : W.C.Ob → ℝ) (Z : W.C.Ob) : W.C.Ob → ℝ → Prop
  | leaf (U : W.C.Ob) : Bound L Z U (L (U*Z))
  | split {U V T a b} (ses : SES V U T)
      (l : Bound L Z V a) (r : Bound L Z T b) : Bound L Z U (a+b)
  | descend {M U a} (hb : W.Bundle M) (pos : 0 < W.r M)
      (p : Bound L Z (M*U) a) : Bound L Z U (a / W.r M)

def envelope (v : W.Place) (L : W.C.Ob → ℝ) (Z : W.C.Ob) :=
  trim v fun X => sSup {a | Bound L Z X a}

namespace Bound
variable (h : Ray v L) {r : ℝ}
include h

/-- Covering bound on any derivation. -/
theorem cover_bound {M} {p : W.C.Arr} (hb : W.Bundle M) (hp : p :ₒ M ⟶ Z) (ep : p.Epi)
    (b : Bound L Z X r) (hx : v.Local X) : r ≤ W.r M * L X := by
  induction b with
  | leaf X =>
    rw [← h.right hb hx]
    exact h.le_of_epi (by wt) ((epi_id X).mul ep) (hx.mul_right M)
  | split ses _ _ ih₁ ih₂ =>
    rw [← h.add ses hx, mul_add]
    exact add_le_add (ih₁ (ses.left hx)) (ih₂ (ses.right hx))

  | descend hm pos _ ih =>
    rw [div_le_iff₀ pos]
    refine (ih (hx.mul_left _)).trans ?_
    rw [h.bundle hm hx]
    exact le_of_eq (by ring)

theorem tensor (hb : W.Bundle B) (b : Bound L Z X r) (hx : v.Local X) :
    Bound L Z (X*B) (W.r B * r) := by
  induction b with
  | leaf X =>
    rw [← h.middle hb hx]
    exact leaf _
  | split ses _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact .split (ses.mul_right hb) (ih₁ (ses.left hx)) (ih₂ (ses.right hx))
  | descend hm pos _ ih =>
    rw [← mul_div_assoc]
    exact .descend hm pos (by rw [← mul_assoc]; exact ih (hx.mul_left _))

theorem refine_sum (b : Bound L Z X r) (hx : v.Local X) (ses : SES A X B) :
    ∃ a c, Bound L Z A a ∧ Bound L Z B c ∧ r ≤ a+c := by
  induction b generalizing A B with
  | leaf X => exact ⟨_,_,.leaf _,.leaf _,h.tensor_subadd ses hx Z⟩
  | split ses' _ _ ih₁ ih₂ =>
    obtain ⟨_,_,_,_,left,right,row,col⟩ := ses'.diamond ses
    obtain ⟨_,_,l₁,l₂,r₁⟩ := ih₁ (ses'.left hx) left
    obtain ⟨_,_,t₁,t₂,r₂⟩ := ih₂ (ses'.right hx) right
    exact ⟨_,_,.split row l₁ t₁, .split col l₂ t₂, by linarith⟩
  | descend hm pos _ ih =>
    obtain ⟨_,_,l,t,e⟩ := ih (hx.mul_left _) (ses.mul_left hm)
    exact ⟨_,_,.descend hm pos l,.descend hm pos t,
      by rw [← add_div]; exact div_le_div_of_nonneg_right e pos.le⟩

/-- The defect bound survives all derivations. -/
theorem defect (b : Bound L (tail v s Y) A r) (ses : SES A X B)
    (hx : v.Killed s X) : r ≤ L (X*Y) - L (B*Y) := by
  induction b generalizing X B with
  | leaf A => exact defect_bound h ses hx Y
  | split ses' _ _ ih₁ ih₂ =>
    obtain ⟨_,left,right⟩ := ses'.assoc ses
    linarith [ih₁ left hx, ih₂ right (left.killed_right hx)]

  | descend hm pos _ ih =>
    rw [div_le_iff₀ pos]
    refine (ih (ses.mul_left hm) (hx.mul_left _)).trans ?_
    have lx := hx.isLocal
    rw [mul_assoc, mul_assoc, h.bundle hm (lx.mul_right Y),
      h.bundle hm ((ses.right lx).mul_right Y), ← mul_sub]
    exact (mul_comm _ _).le

theorem le (b : Bound L Z X r) (hx : v.Local X) : r ≤ envelope v L Z X := by
  rw [envelope, trim_eq hx]
  obtain ⟨p,t,hb,ep⟩ := W.exists_cover Z
  exact le_csSup ⟨_,fun _ b' => cover_bound h hb ⟨rfl,t⟩ ep b' hx⟩ b

end Bound

namespace Envelope

theorem le {c : ℝ} (hx : v.Local X)
    (hb : ∀ ⦃r⦄, Bound L Z X r → r ≤ c) : envelope v L Z X ≤ c := by
  rw [envelope, trim_eq hx]
  exact csSup_le ⟨_,Bound.leaf _⟩ (fun _ b => hb b)

variable (h : Ray v L)
include h

theorem dominated (Z : W.C.Ob) :
    ∃ c, 0 ≤ c ∧ ∀ X, envelope v L Z X ≤ c * L X := by
  obtain ⟨p,t,hb,ep⟩ := W.exists_cover Z
  refine ⟨_, W.r_nonneg p.src, fun X => ?_⟩
  by_cases hx : v.Local X
  · exact le hx fun _ b => b.cover_bound h hb ⟨rfl,t⟩ ep hx
  · rw [envelope, trim_off hx, h.off hx, mul_zero]

theorem sandwich (hx : v.Killed s X) (Y) :
    L (X * tail v s Y) ≤ envelope v L (tail v s Y) X ∧
      envelope v L (tail v s Y) X ≤ L (X*Y) := by
  refine ⟨(Bound.leaf X).le h hx.isLocal, le hx.isLocal fun _ b => ?_⟩
  simpa [h.zero] using b.defect h (SES.refl X) hx

theorem semilength (Z : W.C.Ob) : Semilength v (envelope v L Z) where
  off := fun _ => trim_off
  nonneg X := by
    by_cases hx : v.Local X
    · exact (h.nonneg _).trans ((Bound.leaf X).le h hx)
    · exact (trim_off hx).ge
  add := by
    intro A X B ses hx
    have la := ses.left hx
    have lb := ses.right hx
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine le la fun _ b => ?_
      rw [le_sub_comm]
      exact le lb fun _ b' =>
        le_sub_iff_add_le'.mpr ((Bound.split ses b b').le h hx)
    · refine le hx fun _ b => ?_
      obtain ⟨_,_,b₁,b₂,e⟩ := b.refine_sum h hx ses
      exact e.trans (add_le_add (b₁.le h la) (b₂.le h lb))

theorem ray (Z : W.C.Ob) : Ray v (envelope v L Z) where
  toSemilength := semilength h Z
  bundle := by
    intro A X ha hx
    rcases (W.r_nonneg A).eq_or_lt with e|pos
    · rw [← e, zero_mul]
      obtain ⟨_,_,d⟩ := dominated h Z
      refine le_antisymm ((d _).trans ?_) ((semilength h Z).nonneg _)
      rw [h.bundle ha hx, ← e, zero_mul, mul_zero]
    · apply le_antisymm
      · exact le (hx.mul_left A) fun _ b =>
          (div_le_iff₀' pos).mp ((Bound.descend ha pos b).le h hx)
      · rw [(semilength h Z).comm (hx.mul_left A), ← le_div_iff₀' pos]
        exact le hx fun _ b => (le_div_iff₀' pos).mpr
          ((b.tensor h ha hx).le h (hx.mul_right A))

end Envelope

/-- Every extreme state crosses (given extremality in proportionality form). -/
theorem IsState.crosses (h : IsState v L)
    (prop : ∀ (G : W.C.Ob → ℝ), Ray v G →
      (∃ c, 0 ≤ c ∧ ∀ X, G X ≤ c * L X) →
      ∃ k, ∀ X, G X = k * L X) :
    v.Crosses L := by
  intro s X Y hs hx _
  let Z := tail v s Y
  obtain ⟨k,eq⟩ := prop _ (Envelope.ray h.toRay Z) (Envelope.dominated h.toRay Z)
  have a := Envelope.sandwich h.toRay hx Y
  have b := Envelope.sandwich h.toRay (v.killed_tape hs.le) Y
  rw [eq] at a b
  rw [h.tape hs.le] at b

  have swap : s * (k * L X) = L X * (k * s) := by ring
  exact ⟨(mul_le_mul_of_nonneg_left a.1 hs.le).trans
      (swap.le.trans (mul_le_mul_of_nonneg_left b.2 (h.nonneg X))),
    (mul_le_mul_of_nonneg_left b.1 (h.nonneg X)).trans
      (swap.ge.trans (mul_le_mul_of_nonneg_left a.2 hs.le))⟩

/-! ## Convexity and compactness -/

open Set

def crossing (v : W.Place) : Set (W.C.Ob → ℝ) :=
  states v ∩ {L | v.Crosses L}

omit [W.Strict] in
theorem IsState.combo {G} (h : IsState v L) (g : Ray v G) (a b : ℝ)
    (nn : ∀ X, 0 ≤ a * L X + b * G X)
    (norm : a + b * G (v.tape 1) = 1) :
    IsState v (fun X => a * L X + b * G X) where
  nonneg := nn
  off _ nx := by rw [h.off nx, g.off nx]; ring
  add _ _ _ ses hx := by rw [← h.add ses hx, ← g.add ses hx]; ring
  bundle _ _ ha hx := by rw [h.bundle ha hx, g.bundle ha hx]; ring
  norm := by rw [h.norm, mul_one, norm]

omit [W.Strict] in
theorem convex_states (v : W.Place) : Convex ℝ (states v) := by
  intro L h G g a b ha hb eq
  change IsState v L at h
  change IsState v G at g
  exact h.combo g.toRay a b
    (fun X => add_nonneg (mul_nonneg ha (h.nonneg X)) (mul_nonneg hb (g.nonneg X)))
    (by rw [g.norm, mul_one, eq])

theorem extreme_subset (v : W.Place) :
    (states v).extremePoints ℝ ⊆ crossing v := by
  intro L ext
  have h : IsState v L := ext.1
  refine ⟨h,h.crosses ?_⟩
  intro G g dom
  obtain ⟨c,hc,dom⟩ := dom
  let u := (c + 1)⁻¹
  let k := G (v.tape 1)
  have up : 0 < u := by unfold u; positivity
  have kp : 0 ≤ k := g.nonneg _
  have kc : k ≤ c := by simpa [h.norm] using dom (v.tape 1)
  have uc : u*c ≤ 1 := by
    have : u * (c+1) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have uk := mul_le_mul_of_nonneg_left kc up.le
  let P := fun X => (1-u*k)*L X + u*G X
  let N := fun X => (1+u*k)*L X + -u*G X
  have hp : P ∈ states v :=
    h.combo g _ _ (fun X => add_nonneg
      (mul_nonneg (by linarith) (h.nonneg X)) (mul_nonneg up.le (g.nonneg X)))
      (by unfold k; ring)
  have hn : N ∈ states v := by
    refine h.combo g (1+u*k) (-u) ?_ (by unfold k; ring)
    intro X
    have h1 := mul_le_mul_of_nonneg_left (dom X) up.le
    have h2 := mul_le_mul_of_nonneg_right uc (h.nonneg X)
    have h3 := mul_nonneg (mul_nonneg up.le kp) (h.nonneg X)
    linarith
  have eq : P = L := by
    apply ext.2 hp hn
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext X
    change (1/2)*P X + (1/2)*N X = L X
    unfold P N
    ring
  refine ⟨k,fun X => mul_left_cancel₀ up.ne' ?_⟩
  have e := congrFun eq X
  unfold P at e
  linarith

open Filter Topology

omit [W.Strict] in
theorem closed_states (v : W.Place) : IsClosed (states v) := by
  rw [isClosed_iff_frequently]
  intro L fr
  change ∃ᶠ G in 𝓝 L, IsState v G at fr
  have t (X) := (continuous_apply X).tendsto L
  exact {
    nonneg := fun X => le_of_tendsto_of_tendsto_of_frequently
      tendsto_const_nhds (t X) (fr.mono fun _ g => g.nonneg X)
    off := fun X nx => tendsto_nhds_unique_of_frequently_eq
      (t X) tendsto_const_nhds (fr.mono fun _ g => g.off nx)
    add := fun A X B ses hx => tendsto_nhds_unique_of_frequently_eq
      ((t A).add (t B)) (t X) (fr.mono fun _ g => g.add ses hx)
    bundle := fun A X ha hx => tendsto_nhds_unique_of_frequently_eq
      (t _) ((t X).const_mul _) (fr.mono fun _ g => g.bundle ha hx)
    norm := tendsto_nhds_unique_of_frequently_eq
      (t _) tendsto_const_nhds (fr.mono fun _ g => g.norm)
  }

theorem compact_states (v : W.Place) : IsCompact (states v) := by
  choose M h using states_bounded v
  refine (isCompact_pi_infinite (s := fun X => Icc 0 (M X))
    (fun _ => isCompact_Icc)).of_isClosed_subset (closed_states v) ?_
  exact fun _ g X => ⟨(show IsState v _ from g).nonneg X, h X g⟩

theorem compact_crossing (v : W.Place) : IsCompact (crossing v) := by
  apply (compact_states v).inter_right
  rw [isClosed_iff_frequently]
  intro L fr s X Y hs hx hy
  change ∃ᶠ G in 𝓝 L, v.Crosses G at fr
  have t (A) := (continuous_apply A).tendsto L
  exact ⟨le_of_tendsto_of_tendsto_of_frequently
      ((t _).const_mul s) ((t X).mul (t _)) (fr.mono fun _ g => (g hs hx hy).1),
    le_of_tendsto_of_tendsto_of_frequently
      ((t X).mul (t _)) ((t _).const_mul s) (fr.mono fun _ g => (g hs hx hy).2)⟩

theorem ordinary_hull (v : W.Place) :
    ordinary v ∈ closure (convexHull ℝ (crossing v)) := by
  apply closure_mono (convexHull_mono (extreme_subset v))
  rw [closure_convexHull_extremePoints (compact_states v) (convex_states v)]
  exact ordinary_state v

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
