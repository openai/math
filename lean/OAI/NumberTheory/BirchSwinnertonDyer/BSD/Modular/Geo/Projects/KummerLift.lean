module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.SpotKum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Clean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Principal

/-!
# Kummer lift by patching
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

open Filter

namespace Frame

variable (T : p.Frame q)

private def aff (x : T.J → G q) : p.Family q :=
  fun i P => 1 + T.expand (fun j => i.shift (x j)) P

private lemma aff_good (x : T.J → G q) : Consistent (T.aff x) :=
  fun _ hh _ _ _ _ c => by
    rw [aff,map_add,map_one,T.expand_congr (fun j => c.shift hh (x j).property) c]
    rfl

variable {T} {C : ℝ}

private lemma aff_distance (hc : T.Bound C) (x y : T.J → G q) (P : p.Point i) :
    ‖T.aff x i P - T.aff y i P‖ ≤ ‖x-y‖ * C := by
  rw [aff,aff,add_sub_add_left_eq_sub,← T.expand_sub]
  refine hc.expand (norm_nonneg _) (fun j => ?_) _
  rw [Pi.sub_apply,← map_sub,i.shift_steady _ (sub_mem (x j).property (y j).property)]
  exact norm_le_pi_norm (x-y) j

private lemma aff_zero (T : p.Frame q) (P : p.Point i) : T.aff 0 i P = 1 := by
  simp [aff,expand]

private lemma split (hc : T.Bound C) (d : p.Family q)
    (over : ∀ i, Over (B q) (d i))
    (small : ∀ i P, ‖d i P‖ ≤ (1/2 : ℝ) / C / C)
    (finite : ∀ᶠ i in cofinite, ∀ P, d i P = 0) :
    ∃ u : p.Family q, Consistent u ∧ (∀ i P, Red (u i P) 1) ∧
      (∀ i, Over (E q) (fun P => (1 + d i P) * u i P)) ∧
      (∀ᶠ i in cofinite, ∀ P, IsIntegral (D q) ((1 + d i P) * u i P)) := by
  have pos := hc.pos
  let err (x : T.J → G q) (i) (P) := d i P * T.aff x i P
  have od x i : Over (B q) (err x i) :=
    (over i).mul (((T.aff_good x).over i).mono GB)
  let δ x i j : B q := ⟨_,T.coord_mem (od x i) FB (rigidB q).modest j⟩
  have sm (i j) : ‖δ 0 i j‖ ≤ (1/2 : ℝ) / C := by
    have hb P : ‖err 0 i P‖ ≤ 1/2/C/C := by simpa [err,aff_zero] using small i P
    exact (hc.coord (by positivity) hb j).trans_eq (div_mul_cancel₀ _ pos.ne')
  have contracts (x y i j) : ‖δ x i j - δ y i j‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
    have hb P : ‖(err x i - err y i) P‖ ≤ (1/2 : ℝ)/C/C * (‖x-y‖ * C) := by
      unfold err
      rw [Pi.sub_apply,← mul_sub,norm_mul]
      exact mul_le_mul (small i P) (aff_distance hc x y P) (norm_nonneg _) (by positivity)
    have := hc.coord (by positivity) hb j
    rw [coord_sub] at this
    exact this.trans_eq (by field_simp)
  obtain ⟨x,hx,solve⟩ := solve_principal (by positivity) δ sm contracts
    (finite.mono fun i hi _ _ => Subtype.ext (by simp [δ,coord,err,hi]))
  let z i := (fun j => i.shift (x j)) + T.coord (err x i)
  have e i P : (1 + d i P) * T.aff x i P = 1 + T.expand (z i) P := by
    unfold z
    rw [expand_add,expand_coord,← add_assoc,add_mul,one_mul]
    rfl
  refine ⟨_,T.aff_good x,?_,?_,?_⟩
  · intro i P
    have h := aff_distance hc x 0 P
    rw [aff_zero,sub_zero] at h
    rw [Red.close_iff]
    have := (le_div_iff₀ pos).mp hx
    exact (h.trans this).trans_lt (by norm_num)
  · intro i
    simp_rw [e]
    exact (Over.const (one_mem _)).add (T.over (fun j => DE (solve i j)))
  · have : ∀ᶠ i in cofinite, ∀ j, ∀ P : p.Point i, IsIntegral (D q) (P (T.b j)) :=
      eventually_all.mpr fun _ => p.eventual_integral q _
    filter_upwards [this] with i hi P
    rw [e]
    exact isIntegral_one.add (IsIntegral.sum _ fun j _ => (integral_D (solve i j)).mul (hi j P))

end Frame

variable {m : ℕ} {a : L}

private def Invertible (y : ProbeField q) : Prop :=
  IsIntegral (D q) y ∧ IsIntegral (D q) y⁻¹

private lemma eventual_inv (p : Projects s) (q : Nat.Primes) (ha : IsUnit a) :
    ∀ᶠ i : Spot q in cofinite, ∀ P : p.Point i, Invertible (P a) := by
  filter_upwards [p.eventual_integral q a,p.eventual_integral q ha.unit⁻¹.val] with i hi gi P
  have : P ha.unit⁻¹.val = (P a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul,ha.val_inv_mul,map_one])
  exact ⟨hi P,this ▸ gi P⟩

private lemma local_data (hm : 0 < m) (ha : p.Normal q a)
    (hs : ∀ P : p.Point i, Sound (B q) P m a)
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 1) :
    ∃ d k y : p.Point i → ProbeField q,
      Over (B q) d ∧ Over (E q) k ∧ Over (E q) y ∧
      (∀ P, Invertible (y P)) ∧ (∀ P, ‖d P‖ ≤ ε) ∧
      (∀ P, P a = (k P * (1 + d P))^m * y P) ∧
      ((∀ P : p.Point i, Invertible (P a)) → ∀ P, d P = 0 ∧ k P = 1) := by
  by_cases reg : ∀ P : p.Point i, Invertible (P a)
  · exact ⟨_,_,_,Over.const (zero_mem _),Over.const (one_mem _),Over.pt a,reg,
      fun _ => by rw [norm_zero]; exact he.le,fun _ => by simp,fun _ _ => ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu,eu⟩ := Sound.over hs
  obtain ⟨k,hk,cl⟩ := hu.approx_B he
  have un P : ‖u P‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne' |>.mp
    rw [← norm_pow,eu,ha.norm,one_pow]
  have kn P : ‖k P‖ = 1 := (NA.eq ((norm_sub_rev _ _).trans_lt
    (((cl P).trans hlt).trans_eq (un P).symm))).trans (un P)
  have n P : k P ≠ 0 := norm_pos_iff.mp ((kn P).symm ▸ one_pos)
  refine ⟨_, k, _, (hu.div (hk.mono EB)).sub (Over.const (one_mem _)), hk,
    Over.const (one_mem _), fun _ => ⟨isIntegral_one,by rw [inv_one]; exact isIntegral_one⟩,
    fun P => ?_, fun P => ?_, fun h => (reg h).elim⟩
  · rw [div_sub_one (n P),norm_div,kn,div_one]; exact (cl P).le
  rw [add_sub_cancel,mul_div_cancel₀ _ (n P),eu,mul_one]

/-- Lift a class trivial on the branches to a clean class with representatives
agreeing in residue at vertices (so, for `m` prime to `q`, matching classes
at the vertices). Here the input is a global representative. -/
public lemma patch (hm : 0 < m) (ha : p.Normal q a)
    (hs : ∀ i : Spot q, ∀ P : p.Point i, Sound (B q) P m a) :
    ∃ (χ : Kum m L) (b : L), χ.Clean ℂ ∧ χ.Rep b ∧
      ∀ v : Widget q L, v.Gauss s → v (b-a) < 1 := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (p.Frame q))
  obtain ⟨C,hc⟩ := T.bound_exists
  have pos := hc.pos
  have lt : (1/2 : ℝ) / C / C < 1 := by
    rw [div_lt_one pos,div_lt_iff₀ pos]
    exact (by norm_num : (1:ℝ)/2 < 1).trans_le (one_le_mul_of_one_le_of_one_le hc.one_le hc.one_le)
  choose d k y od ok oy iy sd e fin using fun i => local_data hm ha (hs i) (by positivity) lt
  have good := p.eventual_inv q ha.unit
  obtain ⟨u,hu,ur,uo,ui⟩ := Frame.split hc d od sd
    (good.mono fun i hi P => (fin i hi P).1)
  let z i P := k i P * ((1 + d i P) * u i P)
  have oz i : Over (E q) (z i) := (ok i).mul (uo i)
  let w : p.Family q := fun i P => P a * u i P ^ m
  have ew i P : w i P = z i P ^ m * y i P := by
    unfold w z
    rw [e, ← mul_assoc (k i P), mul_pow (_ * _), mul_right_comm]
  have ow i : Over (E q) (w i) := by
    rw [funext (ew i)]
    exact ((oz i).pow _).mul (oy i)
  have iw : ∀ᶠ i in cofinite, ∀ P, IsIntegral (D q) (w i P) := by
    filter_upwards [good, ui] with i hi gi P
    rw [ew]; unfold z; rw [(fin i hi P).2,one_mul]
    exact ((gi P).pow _).mul (iy i P).1
  obtain ⟨b,hb⟩ := descend ((Consistent.pt a).mul (hu.pow m)) ow iw
  let o := Spot.origin q
  have bn : p.Normal q b := (normal_iff o).mpr (fun P => by
    rw [hb,norm_mul,norm_pow,ha.norm,(ur o P).norm one_ne_zero,one_pow,one_mul])
  have hr : (Kum.unit m bn.unit.unit).Rep b := Kum.rep_unit _ _
  refine ⟨_,_, clean_by_point (p := p) (q := q) hr (fun i P =>
    ⟨_,_,(oz i).captured P,(iy i P).1,(iy i P).2,(hb i P).trans (ew i P)⟩),
    hr, fun v hv => ?_⟩
  obtain ⟨P,rfl⟩ := p.at_vertex o hv
  rw [Point.vert_apply,map_sub,hb,← mul_sub_one,norm_mul,ha.norm,one_mul,← Red.close_iff]
  simpa using (ur _ P).pow m

/-! ### Transfer -/

variable {M : Type} [CommRing M] [Algebra ℂ M] [IsArtinianRing M]
  {t : M} {r : Projects t} (f : M →ₐ[ℂ] L) {v : Widget q L}

private lemma point_lift (s_eq : f t = s) (Q : r.Point i)
    (e : v.comap f = Q.vert) (hd : v.Densifies f) :
    ∃ P : p.Point i, P.vert = v ∧ (∀ b, P (f b) = Q b) := by
  obtain ⟨j,hj,ej⟩ := extend_complete (v.pt.comp f).toRingHom Q.hom.toRingHom
    ((v.densifies_iff f).mp hd) (fun a => by
      change Q.vert a = ‖v.pt (f a)‖
      rw [← e,v.norm_pt]; rfl)
  change ∀ b, j (v.pt (f b)) = Q b at ej
  let P : p.Point i := ⟨{
    j.comp v.pt.toRingHom with
    commutes' a := by
      change j (v.pt _) = _
      rw [← f.commutes,ej,Q.arch]
  }, by change j (v.pt s) = _; rw [← s_eq,ej,Q.at_s]⟩
  exact ⟨P, Widget.ext (fun a => (hj _).trans (v.norm_pt a)), ej⟩

omit [IsArtinianRing M] in
private lemma carries_lift (P : p.Point i) (hd : P.vert.Densifies f)
    (hh : Steady (G q) h) (c : ∀ b, h (P (f b)) = P (f b)) :
    Carries h P P := by
  intro a
  by_contra ne
  have np := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨b,hb⟩ := hd a _ np
  rw [Point.vert_apply] at hb
  have hb' := ((Captured.pt (P := P) _).normG hh).trans_lt hb
  rw [map_sub] at hb
  rw [map_sub,map_sub,c] at hb'
  have := NA.sub_lt hb hb'
  rw [sub_sub_sub_cancel_left] at this
  exact lt_irrefl _ this

private lemma sound_lift (s_eq : f t = s) (hm : ¬ q.val ∣ m)
    (hs : ∀ P : p.Point i, Sound (B q) P m a)
    (Q : r.Point i) (e : v.comap f = Q.vert) (hd : v.Densifies f)
    {b : M} (cl : v (f b - a) < v a) :
    Sound (B q) Q m b := by
  obtain ⟨P,rfl,eP⟩ := point_lift (p := p) f s_eq Q e hd
  obtain ⟨x,c,hx⟩ := hs P
  have transfer {y} (cy : Captured (B q) P y) : Captured (B q) Q y :=
    fun _ hh d => cy _ hh (carries_lift f P hd (hh.steady.mono GB) (fun b => by rw [eP,d]))
  refine sound_close FB (rigidB q) hm (transfer (Captured.pt a)) (transfer c) hx ?_
  rwa [← eP, ← map_sub]

private lemma closer (v : Widget q L) {x y z : L}
    (h : v (x-y) < 1) (g : v (y-z) < 1) : v (x-z) < 1 :=
  sub_add_sub_cancel x y z ▸ (v.add _ _).trans_lt (max_lt h g)

/-- Transfer from a higher cover to a lower one along a section on
vertices. Only needs branch Sound on the higher cover. -/
public lemma transfer (r : Projects t) (s_eq : f t = s)
    (R : Widget q L → Prop) (vert : ∀ v, R v → v.Gauss s)
    (unique : ∀ w, w.Gauss t → ∃! v, R v ∧ v.comap f = w)
    (dense : ∀ v, R v → v.Densifies f)
    (hm : ¬ q.val ∣ m) {χ : Kum m L} (rep : χ.Rep a)
    (ha : p.Normal q a) (hs : ∀ i : Spot q, ∀ P : p.Point i, Sound (B q) P m a) :
    ∃ ψ : Kum m M, ψ.Clean ℂ ∧ ∀ v, R v → v.Silent (χ - Kum.map f ψ) := by
  have vw v (hv : R v) : (v.comap f).Gauss t := by
    rw [Geo.Widget.gauss_comap,s_eq]
    exact vert v hv
  choose u ru eu using fun w hw => (unique w hw).exists
  choose d hd using fun w hw => dense _ (ru w hw) a 1 one_pos
  obtain ⟨b,hb⟩ := r.weak d (fun _ _ => 1) (fun _ _ => one_pos)
  have close v (hv : R v) : v (f b-a) < 1 := by
    let w := v.comap f
    have hw : w.Gauss t := vw v hv
    have e : u w hw = v := (unique w hw).unique ⟨ru _ _,eu _ _⟩ ⟨hv,rfl⟩
    refine closer (y := f (d w hw)) v ?_ (e ▸ hd w hw)
    rw [← map_sub]
    exact hb w hw
  have norm v (hv : R v) := ha v (vert v hv)
  have gap v (hv : R v) : v (f b - a) < v a := by rw [norm v hv]; exact close v hv
  have normb : r.Normal q b := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := (unique w hw).exists
    have : ‖v.pt (f b) - v.pt a‖ < ‖v.pt a‖ := by
      rw [← map_sub,v.norm_pt,v.norm_pt]; exact gap v hv
    rw [Widget.comap_apply,← v.norm_pt,NA.eq this,v.norm_pt,norm v hv]
  obtain ⟨ψ,c,hψ,hc,cl⟩ := patch (prime_pos hm) normb (fun i Q =>
    let ⟨_,hv,e⟩ := (unique _ Q.gauss_s).exists
    sound_lift f s_eq hm (hs i) Q e (dense _ hv) (gap _ hv))
  refine ⟨ψ,hψ,fun v hv => Widget.silent_sub.mpr
    (Widget.eq_of_close hm (hc.map f) rep ?_).symm⟩
  rw [norm v hv]
  refine closer v ?_ (close v hv)
  rw [← map_sub]
  exact cl _ (vw v hv)

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
