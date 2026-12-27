module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Cofree.Partial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Raw.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Extension and localization of partial symbols

The parabolic obstruction can be killed by shrinking level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto.Cofree

/-- Rational transport modulo a level. -/
def Moves (K : Level) (g : G) (r : GQ) (h : G) : Prop :=
  h⁻¹ * ratG r * g ∈ K.sub

variable {K L : Level} {g h k : G} {r s : GQ}

namespace Moves

lemma mono (hr : Moves K g r h) (hle : K ≤ L) : Moves L g r h :=
  Level.sub_mono hle hr

lemma refl (K : Level) (g : G) : Moves K g 1 g := by simp [Moves]

lemma exact_move (K : Level) (he : ratG r * g = h) : Moves K g r h := by
  rw [Moves, mul_assoc, he, inv_mul_cancel]
  exact K.sub.one_mem

lemma shift (g : G) (hk : k ∈ K.sub) : Moves K g 1 (g*k) := by simpa [Moves]

lemma trans (hr : Moves K g r h) (hs : Moves K h s k) : Moves K g (s*r) k := by
  simpa [Moves,mul_assoc] using K.sub.mul_mem hs hr

lemma symm (hr : Moves K g r h) : Moves K h r⁻¹ g := by
  simpa [Moves,mul_assoc] using K.sub.inv_mem hr

lemma pow (hr : Moves K g r g) (n : ℕ) : Moves K g (r^n) g := by
  induction n with
  | zero => rw [pow_zero]; exact refl K g
  | succ n ih => rw [pow_succ]; exact hr.trans ih

lemma factor (hr : Moves K g r h) :
    ∃ k ∈ K.sub, h = ratG r * g * k :=
  ⟨_,K.sub.inv_mem hr, by simp [mul_assoc]⟩

lemma integral (hr : Moves K g r h) (hg : g ∈ large) (hh : h ∈ large) :
    r ∈ GQ.int.range := by
  rw [← int_intersection, ← mem_large]
  simpa [mul_assoc] using mul_mem hh (mul_mem (level_large K hr) (inv_mem hg))

lemma hue (hr : Moves K g r h) (hk : K ≤ neat) (a : Cusp) :
    color h (r • a) = color g a := by
  obtain ⟨k,hk',rfl⟩ := hr.factor
  rw [color_safe _ (level_safe hk hk'),color_rat]

lemma inside_iff (hr : Moves K g r h) (hk : K ≤ neat) (W) (a) :
    inside W h (r • a) ↔ inside W g a := by
  cases W <;> simp only [inside,hr.hue hk]

lemma principal_loop (n : ℕ) (hg : g ∈ large) (r) :
    Moves (Level.principal n) g r g ↔ ratG r ∈ (Level.principal n).sub :=
  (Subgroup.mem_normalizer_iff''.mp (Level.top_le_normalizer _ hg) _).symm

end Moves

/-! ## Parabolic elements -/

def minus : GQ := GQ.scalar (-1)

lemma minus_smul (a : Cusp) : minus • a = a := GQ.scalar_smul _ _

lemma minus_ne : minus ≠ 1 := by
  intro h
  have he := GQ.ext_iff.mp h 0 0
  norm_num [minus] at he

lemma minus_mem (hc : K.Centered) : ratG minus ∈ K.sub := by
  let u : Uhat := fun _ => -1
  have he : ratG minus = includeG (Khat.scalar u) := by
    ext q i j
    simp only [ratG_apply,ratAt_apply,minus,GQ.scalar_apply,
      includeG_apply,includeK_apply,Khat.scalar_apply,GL2.scalar_apply]
    split <;> simp [u]
  rw [he]
  exact hc.scalar_mem u

lemma minus_center : ratG minus ∈ Subgroup.center G := rat_scalar_mem_center _

private lemma upper_cases {γ : SL(2, ℤ)} (h : GQ.int γ • (∞ : Cusp) = ∞) :
    (γ 0 0 = 1 ∧ GQ.int γ = GQ.upper (γ 0 1)) ∨
    (γ 0 0 = -1 ∧ GQ.int γ = minus * GQ.upper (-↑(γ 0 1))) := by
  simp only [GQ.smul_infty_eq,GQ.int_apply,Int.cast_eq_zero] at h
  have hd : γ 0 0 * γ 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,h,mul_zero,sub_zero] using γ.property
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine .inl ⟨ha, GQ.ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha,hd,h]
  · refine .inr ⟨ha, GQ.ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [ha,hd,h,GQ.mul_apply,minus]

lemma upper_pt (hr : r ∈ GQ.int.range) (h : r • (∞ : Cusp) = ∞) :
    ∃ m : ℤ, r • pt 0 = pt m ∧ (m = 0 → r = 1 ∨ r = minus) := by
  obtain ⟨γ,rfl⟩ := hr
  rcases upper_cases h with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he]
    exact ⟨γ 0 1, by simp [pt,GQ.smul_zero], fun hz => .inl (by simp [hz])⟩
  · rw [he,mul_smul,minus_smul]
    exact ⟨-(γ 0 1), by simp [pt,GQ.smul_zero], fun hz => .inr (by simp [neg_eq_zero.mp hz])⟩

private lemma principal_upper (N : ℕ) [NeZero N] (a : ℤ) :
    ratG (GQ.upper (↑N * a)) ∈ (Level.principal N).sub := by
  have he : ratG (GQ.upper (↑N * a)) =
      includeG (Khat.upper (↑N * a)) := G.ext fun q => by simp
  rw [he,Level.include_mem_principal]
  simp

private lemma upper_pow (a : ℚ) (m : ℕ) :
    (GQ.upper a)^m = GQ.upper (↑m * a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,GQ.upper_add]

private lemma upper_root {N m : ℕ} [NeZero N] [NeZero m] (hN : 3 ∣ N)
    (hr : ratG r ∈ (Level.principal (N*m)).sub)
    (h : r • (∞ : Cusp) = ∞) :
    ∃ s : GQ, ratG s ∈ (Level.principal N).sub ∧ s^m = r := by
  obtain ⟨γ,rfl⟩ := (int_intersection r).mp ((Level.principal _).le_range hr)
  rw [rat_int,Level.include_mem_principal] at hr
  rcases upper_cases h with ⟨_,he⟩ | ⟨ha,_⟩
  · have hz := GL2.ext_iff.mp hr 0 1
    simp at hz
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
    refine ⟨_,principal_upper N a,?_⟩
    rw [upper_pow,he,ha]
    push_cast
    congr 1
    ring
  · have hz := GL2.ext_iff.mp hr 0 0
    simp [ha] at hz
    have hd := dvd_mul_of_dvd_left hN m
    have he := congrArg (ZMod.castHom hd (ZMod 3)) hz
    rw [map_neg,map_one] at he
    exact ((by decide : (-1 : ZMod 3) ≠ 1) he).elim

lemma parabolic_shrink (K : Level) {m : ℕ} (hm : m ≠ 0) :
    ∃ L ≤ K, ∀ g a r, Moves L g r g → r • (a : Cusp) = a →
      ∃ s, Moves K g s g ∧ s^m = r := by
  obtain ⟨n,hn,hk⟩ := K.exists_principal_le
  let N := 3*n
  have hN : N ≠ 0 := mul_ne_zero (by decide) hn
  have : NeZero N := ⟨hN⟩
  have : NeZero m := ⟨hm⟩
  have hp : Level.principal N ≤ K :=
    (Level.principal_le hN (dvd_mul_left n 3)).trans hk
  refine ⟨Level.principal (N*m),
    (Level.principal_le (mul_ne_zero hN hm) (dvd_mul_right N m)).trans hp, ?_⟩
  intro g a r hr ha
  obtain ⟨u,k,hk,hg,rfl⟩ := normalize g a
  have hmove := Moves.exact_move (Level.principal (N*m)) hg
  have hj := (Moves.principal_loop _ hk _).mp ((hmove.trans hr).trans hmove.symm)
  obtain ⟨s,hs,he⟩ := upper_root (dvd_mul_right 3 n) hj (by rw [mul_smul,mul_smul,ha,inv_smul_smul])
  have hs' := ((Moves.principal_loop _ hk _).mpr hs).mono hp
  have hmove' := Moves.exact_move K hg
  exact ⟨_,hmove'.symm.trans (hs'.trans hmove'), by rw [conj_pow,he]; group⟩

variable {M : Type*} [AddCommGroup M] {v : V M} {W : Window} {a b : Cusp}

namespace Partial

lemma move (hv : Partial W v) (hf : Fixed K v) (hr : Moves K g r h) (a b) :
    v ⟨h,r • a,r • b⟩ = v ⟨g,a,b⟩ := by
  obtain ⟨k,hk,rfl⟩ := hr.factor
  exact (V.shift hf hk ((Arc.mk g a b).rat r)).trans (hv.rat ..)

lemma period_pow (hv : Partial W v) (hf : Fixed K v) (hk : K ≤ neat)
    (hr : Moves K g r g) (ha : inside W g a) (m : ℕ) :
    v ⟨g,a,(r^m) • a⟩ = m • v ⟨g,a,r • a⟩ := by
  induction m with
  | zero => simp [hv.self]
  | succ m ih =>
    have hw (n) := ((hr.pow n).inside_iff hk _ _).mpr ha
    rw [← hv.cocycle ha (hw m) (hw _),ih,pow_succ,mul_smul,hv.move hf (hr.pow m),succ_nsmul]

lemma periods_vanish (hv : Partial W v) (hf : Fixed K v) (hk : K ≤ neat)
    {m : ℕ} (hm : m ≠ 0) (hz : m • v = 0) :
    ∃ L ≤ K, ∀ g a r, Moves L g r g → r • (a : Cusp) = a →
      ∀ b, inside W g b → v ⟨g,b,r • b⟩ = 0 := by
  obtain ⟨L,hl,h⟩ := parabolic_shrink K hm
  refine ⟨L,hl,?_⟩
  intro g a r hr ha b hb
  obtain ⟨s,hs,rfl⟩ := h g a r hr ha
  rw [hv.period_pow hf hk hs hb]
  exact V.ext_iff.mp hz _

private lemma pick (W) (hk : K ≤ neat) :
    ∃ f : G → Cusp → Cusp,
      (∀ g a, inside W g (f g a)) ∧
      (∀ g a, inside W g a → f g a = a) ∧
      ∀ g a r h, Moves K g r h → ∃ s, Moves K g s h ∧
        s • a = r • a ∧ s • f g a = f h (r • a) := by
  let P (g : G) (a : Cusp) (x : G × Cusp) :=
    ∃ r, Moves K x.1 r g ∧ r • x.2 = a
  let base g a := Classical.epsilon (P g a)
  have forward {g a r h} (hr : Moves K g r h) {x} :
      P g a x → P h (r • a) x := by
    rintro ⟨s,hs,rfl⟩
    exact ⟨_,hs.trans hr,mul_smul ..⟩
  have unique {g a r h} (hr : Moves K g r h) :
      base g a = base h (r • a) := by
    refine congrArg Classical.epsilon (funext fun x => propext ⟨forward hr,?_⟩)
    intro hx
    simpa using forward hr.symm hx
  have hb (g a) : P g a (base g a) :=
    Classical.epsilon_spec (show ∃ x, P g a x from ⟨(g,a),1,Moves.refl K g,one_smul ..⟩)
  choose u hu he using hb
  have choose_inner (x : G × Cusp) :
      ∃ b, inside W x.1 b ∧ (inside W x.1 x.2 → b = x.2) := by
    by_cases hx : inside W x.1 x.2
    · exact ⟨_,hx,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := inside_exists W x.1
    exact ⟨_,hb,fun h => (hx h).elim⟩
  choose c hc hc' using choose_inner
  refine ⟨fun g a => u g a • c (base g a),
    fun g a => ((hu g a).inside_iff hk ..).mpr (hc _), ?_, ?_⟩
  · intro g a ha
    change u g a • c (base g a) = a
    rw [hc' _ (((hu g a).inside_iff hk W _).mp (by rwa [he])), he]
  · intro g a r h hr
    refine ⟨u h (r • a) * (u g a)⁻¹, (hu g a).symm.trans ?_, ?_, ?_⟩
    · rw [unique hr]; exact hu _ _
    · rw [mul_smul,inv_smul_eq_iff.mpr (he g a).symm,unique hr,he]
    · rw [mul_smul,inv_smul_smul,unique hr]

theorem extend (hv : Partial W v) (hk : K ≤ neat) (hf : Fixed K v)
    {m : ℕ} (hm : m ≠ 0) (hz : m • v = 0) :
    ∃ y : Raw M, res W y = v := by
  obtain ⟨L,hl,hper⟩ := hv.periods_vanish hf hk hm hz
  obtain ⟨f,hw,he,hpick⟩ := pick W (hl.trans hk)
  have transport {g r h} (hr : Moves L g r h) (a b) :
      v ⟨h,f h (r • a),f h (r • b)⟩ = v ⟨g,f g a,f g b⟩ := by
    have hin (a) := (hr.inside_iff (hl.trans hk) _ _).mpr (hw g a)
    have path (a) : v ⟨h,r • f g a,f h (r • a)⟩ = 0 := by
      obtain ⟨s,hs,ha,h⟩ := hpick g a r h hr
      have hv := hper _ (r • a) _ (hr.symm.trans hs)
        (by rw [mul_smul,inv_smul_smul,ha]) _ (hin a)
      rwa [mul_smul, inv_smul_smul, h] at hv
    rw [← hv.move hf (hr.mono hl)]
    have eq1 := hv.cocycle (hin a) (hw h (r • a)) (hw h (r • b))
    have eq2 := hv.cocycle (hin a) (hin b) (hw h (r • b))
    rw [path,zero_add] at eq1
    rw [path,add_zero] at eq2
    exact eq1.trans eq2.symm
  let y : Raw M :=
    { val := fun g a b => v ⟨g,f g a,f g b⟩
      cocycle := fun _ _ _ _ => hv.cocycle (hw _ _) (hw _ _) (hw _ _)
      covariant := fun r g => transport (Moves.exact_move L rfl)
      smooth' := ⟨L, fun _ hk g a b => by
        simpa using transport (Moves.shift g hk) a b⟩ }
  refine ⟨y,V.ext fun Q => ?_⟩
  by_cases hq : Q.In W
  · rw [res_in _ hq]
    change v ⟨Q.g, f Q.g Q.a, f Q.g Q.b⟩ = _
    rw [he _ _ hq.1,he _ _ hq.2]
  · rw [res_out _ hq,hv.out hq]

end Partial

end BSD.Modular.Auto.Cofree

namespace BSD.Modular.Auto.Cofree

/-! ## Localization -/

open Filter

structure Nice (K : Level) : Prop where
  le : K ≤ neat
  center : K.Centered

variable {K : Level} {p q : Nat.Primes} {t : Packet p} {W : Window}

lemma nice_center (hk : K ≤ neat) : Nice K.center :=
  ⟨(Level.center_le neat_centered).mpr hk, K.centered_center⟩

lemma Nice.iwahori (hk : Nice K) (h : q ≠ prime3) :
    Nice (K.update q (iw q)) :=
  ⟨(update_le_neat _ h).mpr hk.le, hk.center.update iw_centered⟩

lemma boundary_of_res_zero {M : Type*} [AddCommGroup M] {y : Raw M}
    (hy : res W y = 0) : y.Boundary := by
  obtain ⟨K,hf⟩ := y.smooth
  refine ⟨K ⊓ neat, Raw.BoundaryAt.of_exists (hf.mono inf_le_left) ?_⟩
  intro g r hr
  obtain ⟨a,ha⟩ := inside_exists W g
  have hb := ((show Moves _ g r g from hr).inside_iff inf_le_right W a).mpr ha
  exact ⟨a, (res_in y (Q := ⟨g,a,r • a⟩) ⟨ha,hb⟩).symm.trans (V.ext_iff.mp hy _)⟩


lemma loc_eq_of_res (t : Packet p) {y z : Raw (PMod p)}
    (h : res W y = res W z) :
    Raw.loc t y = Raw.loc t z := by
  rw [← sub_eq_zero,← map_sub]
  exact (boundary_of_res_zero (W := W) (by rw [map_sub,h,sub_self])).loc_zero t

lemma fixed_loc_of_res (t : Packet p) {y : Raw (PMod p)} (hk : K ≤ neat)
    (hf : Fixed K (res W y)) :
    Fixed K (Raw.loc t y) := by
  intro g hg
  rw [← Raw.loc_translate]
  exact loc_eq_of_res t (by rw [res_translate W (level_safe hk hg),hf g hg])

def cut (W : Window) : H t →+ V (PMod p) :=
  (res W).comp H.raw.toAddMonoidHom

lemma cut_injective (W : Window) : Function.Injective (cut (t := t) W) := by
  intro x y h
  apply H.ext
  simpa using loc_eq_of_res t (show res W x.raw = res W y.raw from h)

lemma partial_cut (W) (x : H t) : Partial W (cut W x) :=
  partial_res _ _

lemma cut_translate (W) {g} (hg : g ∈ safe) (x : H t) :
    cut W (g • x) = g • cut W x :=
  res_translate _ hg _

/-- Link between a partial symbol and the full localization of a lift. -/
def Link (W : Window) (v : V (PMod p)) (x : H t) : Prop :=
  ∃ y : Raw (PMod p), res W y = v ∧ Raw.loc t y = x.raw

lemma link_cut (W) (x : H t) : Link W (cut W x) x :=
  ⟨x.raw,rfl,Raw.loc_raw x⟩

variable {v v' : V (PMod p)} {x x' : H t}

namespace Link

lemma unique (hx : Link W v x) (hx' : Link W v x') : x = x' := by
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨z,hz,he'⟩ := hx'
  exact H.ext (by rw [← he,← he']; exact loc_eq_of_res t (hy.trans hz.symm))

lemma congr (hx : Link W v x) (hx' : Link W v' x') (h : v = v') : x = x' := by
  subst v'
  exact hx.unique hx'

lemma zero : Link W 0 (0 : H t) := by simpa using link_cut W (0 : H t)

lemma add (hx : Link W v x) (hx' : Link W v' x') : Link W (v+v') (x+x') := by
  obtain ⟨y,rfl,he⟩ := hx
  obtain ⟨z,rfl,he'⟩ := hx'
  exact ⟨y+z,map_add ..,by rw [map_add,map_add,he,he']⟩

lemma sum {ι : Type*} (s : Finset ι) {v : ι → V (PMod p)} {x : ι → H t}
    (h : ∀ i, Link W (v i) (x i)) : Link W (∑ i ∈ s, v i) (∑ i ∈ s, x i) := by
  choose y hy he using h
  exact ⟨∑ i ∈ s, y i, by simp [hy], by simp [he]⟩

lemma translate (hx : Link W v x) {g} (hg : g ∈ safe) :
    Link W (g • v) (g • x) := by
  obtain ⟨y,rfl,he⟩ := hx
  exact ⟨g • y,res_translate W hg y,by rw [Raw.loc_translate,he,H.raw_translate]⟩

lemma fixed (hx : Link W v x) (hk : K ≤ neat) (hf : Fixed K v) : Fixed K x :=
  fun g hg => (hx.translate (level_safe hk hg)).congr hx (hf g hg)

lemma projects (hx : Link W v x) : Projects t hecke v (cut W x) := by
  obtain ⟨y,rfl,he⟩ := hx
  change Projects t hecke _ (res W x.raw)
  rw [← he]
  refine (Raw.projects_loc t y).map (res W) ?_
  filter_upwards [eventually_cofinite_ne prime3] with q hq
  exact HereMap.map_hecke (fun g => res_translate W (here_safe hq g))

lemma cut_eq (hx : Link W v x) (hl : Localized t v) : cut W x = v :=
  hx.projects.unique hl.projects

end Link

theorem Partial.link (hv : Partial W v) (t : Packet p) (hk : Nice K)
    (hf : Fixed K v) {m : ℕ} (hm : m ≠ 0) (hz : m • v = 0) :
    ∃ x : H t, Link W v x := by
  obtain ⟨y,rfl⟩ := hv.extend hk.le hf hm hz
  have hc := Raw.central (fixed_loc_of_res t hk.le hf) hk.center
  exact ⟨H.mk _ hc (Raw.localized_loc ..),y,rfl,rfl⟩

theorem Partial.lift (hv : Partial W v) (hk : Nice K)
    (hf : Fixed K v) {m : ℕ} (hm : m ≠ 0) (hz : m • v = 0) (hl : Localized t v) :
    ∃ x : H t, Fixed K x ∧ cut W x = v := by
  obtain ⟨x,hx⟩ := hv.link t hk hf hm hz
  exact ⟨x,hx.fixed hk.le hf,hx.cut_eq hl⟩

end BSD.Modular.Auto.Cofree

end OAI.NumberTheory.BirchSwinnertonDyer
