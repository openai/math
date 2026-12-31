module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Restrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Coarse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Moving packets

Work across eval on one sector at a time. To get crossing, pool back
to a prime place. The intersection with the target slot range on tape
is harmless by the slot crossing law.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock

open Langlands
open Mixed Filter
open scoped Langlands.Ac
open scoped Topology
variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}

lemma triangle_ev {F : GField} (hp : P.Over F.toLField) (a) (I : Box 0.54)
    (i) (hk : 0 < k) (d) (le : k*d ≤ I.age) :
    ∀ᶠ w in atTop, (s.ev a I w).push (s.E a I i P k d w) = s.T a w I.band i P k d := by
  filter_upwards [s.eq_pull a I i P hk d,fits a I.band i hp hk d,eventually_ge_atTop 0]
    with w e f hw
  have bound := (s.has.triangles _ a hw).bound trivial f
  rw [e,Mor.push_pull,inf_eq_left]
  refine bound.trans ?_
  rw [← s.age_ev a le hw]
  exact Mor.push_le_range ..

variable [Arith.HaveCanSpec] [B.R.GroupingKit]
variable (l : Lens) {x y : ℝ}

/-- Local comparison from a triangle move. -/
lemma move (h : x ≤ y) (a : Shape) (I K : Box 0.54) (i)
    (hp : l.ok P) (hq : l.ok Q)
    (hk : 0 < k) (m : Tri.Match l.v I.band K.band P Q k)
    {t} (le : t ≤ K.age) (d e : ℝ)
    (dur : y - x ≤ min I.band.lower K.band.lower *
      ((e + t/k - (d + I.age/k)) * k * logPrime l.v.p)) :
    ∀ᶠ w in atTop,
      (s.rEv (l.loc B) x y a K w).pull
        ((s.rEv (l.loc B) x y a I w).push (s.δ l x y a I w i P d)) ≤
      s.δ l x y a K w i Q e ⊔ sp (l.loc B) x y (s.age a K t w) := by
  let D := d + I.age/k
  let E := e + t/k
  have g : K.age ≤ max K.age (k*E) := le_max_left ..
  let H : Box 0.54 := ⟨K.band,_,K.pos.trans_le g⟩
  have sub : K ≤ H := ⟨le_rfl,g⟩
  filter_upwards [fits a I.band i hp hk D,fits a K.band i hq hk E,
    eventually_gt_atTop I.mass,eventually_gt_atTop H.mass,
    s.triangle_ev hq a H i hk E (le_max_right ..),s.eq_pull a I i P hk D]
    with w fp fq wi wh eq ep
  have w0 := (I.mass_pos.trans wi).le
  have r : s.rRes (l.loc B) x y a H K w ≫ₐ s.rEv (l.loc B) x y a H w =
      s.rEv (l.loc B) x y a K w := by rw [← AF.map_seq,(s.laws a).res_ev sub w0]
  rw [← s.shorter l h a i e hq K g le, ← r, Mor.seq_pull]
  apply Mor.pull_mono
  apply ((s.ev_monic (l.loc B) x y a wh).push_le_push).mp
  rw [Mor.push_pull,s.ev_sp _ _ a wh]
  refine inf_le_left.trans ?_
  rw [δ,s.ev_sp _ _ a wi]
  refine le_trans ?_ (((s.has.triangles _ a w0).match_le l.v trivial fp fq l.hp l.ram m h dur).trans ?_)
  · apply (l.loc B).canSpec.sp_mono
    rw [Mor.push_le_iff, ← ep]
    exact s.incline a I i P d hk w
  · apply (l.loc B).canSpec.sp_mono
    rw [← eq]
    exact Mor.push_mono _ (s.decline a H i Q e hk (le.trans g) _)

lemma lens_slab (h : x ≤ y) (a) (I : Box 0.54) (i)
    (hp : l.ok P) (hq : l.ok Q) (pos : 0 < Site.contact l.v P Q)
    {t e} (le : t ≤ I.age)
    (dur : y - x ≤ I.band.lower *
      ((e-d) * Site.contact l.v P Q - (I.age-t) * logPrime l.v.p)) (w) :
    s.δ l x y a I w i P d ≤ s.δ l x y a I w i Q e ⊔ sp (l.loc B) x y (s.age a I t w) := by
  have lg : 0 < logPrime l.v.p := lt_trans (by norm_num) ((s.laws a).lt_logPrime _)
  let k := Site.contact l.v P Q / logPrime l.v.p
  have hk : 0 < k := div_pos pos lg
  have k_eq : Site.contact l.v P Q = k * logPrime l.v.p := (div_mul_cancel₀ _ lg.ne').symm
  obtain ⟨u,hu,g⟩ := ((eventually_ge_atTop w).and (s.move l h a I I i hp hq hk
    (.inr ⟨rfl,k_eq⟩) le d e (dur.trans_eq (by
      rw [min_self,k_eq]
      field_simp [hk.ne']
      ring)))).exists
  obtain ⟨q,hq⟩ := away B l.v
  rw [δ,δ, ← s.rad_sp x y hq (s.M_invariant _ _ _ P d) hu,
    ← s.rad_sp x y hq (s.M_invariant _ _ _ Q e) hu,
    ← s.rad_sp x y hq (s.age_invariant _ le) hu, ← Mor.push_sup]
  exact Mor.push_mono _ ((Mor.push_le_iff.mp le_rfl).trans g)

abbrev onTape (a : Shape) (I : Box 0.54) (w) (i : ℕ) (P : Site) (d : ℝ) : (s.X a w).Cut :=
  (s.ev a I w).push (s.M a I i P d w)

/-- Tape-side comparison after intersecting with target box. -/
lemma pitch_sector (a) {j} (c : Cross l.v.p j K I x y) (i)
    (hp : l.ok P) (hq : l.ok Q) (step : Site.Matched l.v.p j P Q)
    {e} (lt : d < e) :
    ∀ᶠ w in atTop,
      sp (l.loc B) x y (s.onTape a I w i P d) ⊓
        sp (l.loc B) x y (A := s.X a w) (s.ev a K w).range ≤
      sp (l.loc B) x y (s.onTape a K w i Q e) := by
  let k := K.age / (e-d)
  have hk : 0 < k := div_pos K.pos (sub_pos.mpr lt)
  have dur : y - x ≤ min I.band.lower K.band.lower *
      ((e + 0/k - (d + I.age/k)) * k * logPrime l.v.p) := by
    refine c.bound.trans_eq ?_
    have eq : (e + 0/k - (d + I.age/k)) * k = K.age - I.age := by
      rw [zero_div, add_zero, ← sub_sub, sub_mul,div_mul_cancel₀ _ hk.ne',
        mul_comm _ k, div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')]
    rw [eq,min_comm,crossDepth,mul_comm]
  filter_upwards [s.move l c.le a I K i hp hq hk (.inl ⟨j,c.band,step⟩) K.pos.le d e dur,
    eventually_gt_atTop I.mass,eventually_gt_atTop K.mass] with w g hw wk
  rw [onTape,onTape,← s.ev_sp x y a hw, ← s.ev_sp x y a wk, ← Mor.push_top,
    ← s.ev_sp x y a wk]
  rw [show sp (l.loc B) x y (A := s.S a K w) ⊤ = ⊤ by simp [sp],
    Mor.push_top, ← Mor.push_pull]
  exact Mor.push_mono _ (by simpa [age,sp] using g)

omit [B.R.GroupingKit] [Arith.HaveCanSpec] in
lemma lens_cyclo_aux (n : ℕ) (v : FinPlace (DyadRoot.cyclo n)) (hp : 5 ≤ v.p.val) :
    v.ramIdx ℚ = 1 := DyadRoot.ramIdx_cyclo v (by omega)

abbrev lens_cyclo (n : ℕ) (v : FinPlace (DyadRoot.cyclo n)) (hp : 5 ≤ v.p.val) : Lens :=
  ⟨_,v,hp,lens_cyclo_aux _ _ hp⟩

variable {p : Nat.Primes}

lemma pitch_pool (hp : 5 ≤ p.val) (a) {j} (c : Cross p j K I x y) (i)
    (step : Site.Matched p j P Q) {e} (lt : d < e) :
    ∀ᶠ w in atTop,
      sp (B.prime p) x y (s.onTape a I w i P d) ⊓
        sp (B.prime p) x y (A := s.X a w) (s.ev a K w).range ≤
      sp (B.prime p) x y (s.onTape a K w i Q e) := by
  classical
  obtain ⟨n,hn⟩ := sites {P,Q} id
  let F := (DyadRoot.cyclo n).toLField
  let G := B.groups_prime F p
  have := G.finite
  have ev : ∀ᶠ w in atTop, ∀ v : {v : FinPlace F // v.p = p},
      sp (spot B v.val) x y (s.onTape a I w i P d) ⊓
        sp (spot B v.val) x y (A := s.X a w) (s.ev a K w).range ≤
      sp (spot B v.val) x y (s.onTape a K w i Q e) := by
    rw [eventually_all]
    rintro ⟨v,rfl⟩
    exact s.pitch_sector (lens_cyclo n v hp) a c i
      (hn P (by simp)) (hn Q (by simp)) step lt
  filter_upwards [ev] with w g
  apply Jets.pool G
  intro v
  rw [(G.sector v).partOut_push_inf,G.canSpec.2 v,G.canSpec.2 v,G.canSpec.2 v]
  exact g v

abbrev pass (p : Nat.Primes) (a I K w x y) := (s.tape a).cross p K I w x y

open scoped Langlands.RankMetric in
lemma cross (hp : 5 ≤ p.val) (a) {j} (c : Cross p j K I x y) (i)
    (step : Site.Matched p j P Q) (d w) :
    (s.pass p a I K w x y).push (sp (B.prime p) x y (s.M a I i P d w)) ≤
      sp (B.prime p) x y (s.M a K i Q d w) := by
  refine ge_of_tendsto (((B.prime p).canSpec.continuous_sp x y _).continuousAt.tendsto.comp
    (s.right a K i Q d w)) ?_
  filter_upwards [self_mem_nhdsWithin] with e lt
  change _ ≤ sp (B.prime p) x y (s.M a K i Q e w)
  obtain ⟨v,⟨⟨g,i0⟩,k0⟩,le⟩ := ((((s.pitch_pool hp a c i step lt).and
    (eventually_gt_atTop I.mass)).and (eventually_gt_atTop K.mass)).and
    (eventually_ge_atTop w)).exists
  obtain ⟨q,hq⟩ := away_prime B p
  have rr : s.pass p a I K v x y ≫ₐ s.rRad (B.prime p) x y a q K w v =
      s.rRad (B.prime p) x y a q I w v ≫ₐ s.pass p a I K w x y :=
    (s.laws a).cross_radS q c le
  rw [← s.rad_sp x y hq (s.M_invariant a I i P d) le]
  rw [← s.rad_sp x y hq (s.M_invariant a K i Q e) le, ← Mor.seq_push, ← rr,Mor.seq_push]
  apply Mor.push_mono
  apply (s.ev_monic (B.prime p) x y a k0).push_le_push.mp
  rw [onTape,onTape,← s.ev_sp x y a i0, ← s.ev_sp x y a k0, ← Mor.push_top,
    ← s.ev_sp x y a k0, show sp (B.prime p) x y (A := s.S a K v) ⊤ = ⊤ by simp [sp],
    Mor.push_top] at g
  refine le_trans (le_inf ?_ (Mor.push_le_range ..)) g
  have re : s.pass p a I K v x y ≫ₐ s.rEv (B.prime p) x y a K v =
      s.rEv (B.prime p) x y a I v := (s.laws a).cross_ev c (I.mass_pos.trans i0).le
  rw [← Mor.seq_push,re]

/-! ## Refinement to arbitrary sector -/

section
variable {A : B.R.Bundle}

/-- For transporting lattice expressions. -/
inductive Term (X : Type)
  | var : X → Term X
  | bot
  | cap : Term X → Term X → Term X
  | cup : Term X → Term X → Term X

def Term.eval (v : B.R.Place) (x y : ℝ) : Term A.Cut → Sb (v.reduce x y A.obj)
  | var z => sp v x y z
  | bot => ⊥
  | cap f g => f.eval v x y ⊓ g.eval v x y
  | cup f g => f.eval v x y ⊔ g.eval v x y

lemma Term.part {v w : B.R.Place} (h : w.SectorOf v) (x y) (t : Term A.Cut) :
    (v.partOut w x y A.obj).push (t.eval v x y) = t.eval w x y := by
  induction t with
  | var => exact h.canSpec ..
  | bot => exact Mor.push_bot _
  | cap _ _ hf hg => rw [eval, h.partOut_push_inf,hf,hg,eval]
  | cup _ _ hf hg => rw [eval, Mor.push_sup,hf,hg,eval]

omit [B.R.GroupingKit] [B.Valid] [Arith.HaveCanSpec] in
lemma Term.sum {α : Type} (f : Finset α) (z : α → A.Cut) :
    ∃ t : Term A.Cut, ∀ v x y, t.eval v x y = f.sup fun i => sp v x y (z i) := by
  classical
  induction f using Finset.induction_on with
  | empty => exact ⟨.bot,by simp [eval]⟩
  | @insert i f _ ih =>
    obtain ⟨t,h⟩ := ih
    exact ⟨.cup (.var (z i)) t,by simp [eval,h]⟩

variable {F : LField}

omit [Arith.HaveCanSpec] in
private lemma dist_restrict {G : LField} (h : F ≤ G) (w : FinPlace G)
    (hp : P.Over F) (hq : Q.Over F) :
    Site.dist (w.restrict (LField.incl h)) P Q = Site.dist w P Q := by
  rw [Site.dist, Site.dist, FinPlace.abv_restrict]
  congr 1
  apply G.emb.injective
  rw [LField.emb_incl,hp.emb_det' hq,(hp.mono h).emb_det' (hq.mono h)]

lemma transfer (v : FinPlace F) (hp : 5 ≤ v.p.val) (f : Finset Site)
    (hf : ∀ P ∈ f, P.Over F) (r t : Term A.Cut)
    (g : ∀ l : Lens, l.v.p = v.p → (∀ P ∈ f, l.ok P) →
      (∀ P ∈ f, ∀ Q ∈ f, Site.dist l.v P Q = Site.dist v P Q) →
      r.eval (l.loc B) x y ≤ t.eval (l.loc B) x y) :
    r.eval (spot B v) x y ≤ t.eval (spot B v) x y := by
  obtain ⟨n,hn⟩ := sites f id
  let G := (DyadRoot.cyclo n).toLField
  have a : F ≤ F ⊔ G := le_sup_left
  have b : G ≤ F ⊔ G := le_sup_right
  have hv := B.groups_fin a v
  apply Jets.pool hv
  intro i
  rw [r.part (hv.sector i),t.part (hv.sector i)]
  rcases i with ⟨w,rfl⟩
  have e : (w.restrict (LField.incl b)).p = (w.restrict (LField.incl a)).p := by
    rw [FinPlace.p_restrict,FinPlace.p_restrict]
  let L := lens_cyclo n (w.restrict (LField.incl b)) (by rwa [e])
  have sector : (spot B w).SectorOf (L.loc B) := B.subsector b (.finite w)
  rw [← r.part sector, ← t.part sector]
  exact Mor.push_mono _ (g L e hn fun P p Q q =>
    (dist_restrict b w (hn P p) (hn Q q)).trans (dist_restrict a w (hf P p) (hf Q q)).symm)

lemma slab (v : FinPlace F) (prime : 5 ≤ v.p.val) (h : x ≤ y) (a) (I : Box 0.54) (i)
    (hp : P.Over F) (hq : Q.Over F) (pos : 0 < Site.contact v P Q)
    {t e} (le : t ≤ I.age)
    (dur : y - x ≤ I.band.lower *
      ((e-d) * Site.contact v P Q - (I.age-t) * logPrime v.p)) (w) :
    sp (spot B v) x y (s.M a I i P d w) ≤
      sp (spot B v) x y (s.age a I t w) ⊔ sp (spot B v) x y (s.M a I i Q e w) := by
  classical
  rw [sup_comm]
  refine transfer v prime {P,Q} (by simp [hp,hq]) (.var (s.M a I i P d w))
    (.cup (.var (s.M a I i Q e w)) (.var (s.age a I t w))) (x := x) (y := y) ?_
  intro L eq ok g
  have c : Site.contact L.v P Q = Site.contact v P Q := by
    rw [Site.contact,g P (by simp) Q (by simp)]; rfl
  exact s.lens_slab L h a I i (ok P (by simp)) (ok Q (by simp))
    (by rwa [c]) le (by rwa [c,eq]) w

lemma sp_indep (v : FinPlace F) (prime : 5 ≤ v.p.val) (h : x ≤ y)
    (a : Shape) (I w i) (f : Finset Site) (D : Site → ℝ)
    (over : ∀ P ∈ f, P.Over F)
    (sep : (f : Set Site).Pairwise (fun P Q => Site.dist v P Q = 1))
    (total : (∑ P ∈ f, a.frac i (D P)) ≤ 1) :
    f.SupIndep fun P => sp (spot B v) x y (s.M a I i P (D P) w) := by
  intro t sub p hp no
  obtain ⟨z,hz⟩ := Term.sum t (fun P => s.M a I i P (D P) w)
  rw [disjoint_iff,← hz]
  refine bot_unique (transfer v prime f over (.cap (.var (s.M a I i p (D p) w)) z)
    .bot (x := x) (y := y) ?_)
  intro L _ ok g
  rw [Term.eval,Term.eval,hz]
  exact (disjoint_iff.mp (s.lens_indep L h a I w i f D ok
    (fun P hp Q hq ne => (g P hp Q hq).trans (sep hp hq ne)) total sub hp no)).le

lemma sp_mds (v : FinPlace F) (prime : 5 ≤ v.p.val) (h : x ≤ y)
    (a : Shape) (I w i) (f : Finset Site) (D : Site → ℝ)
    (over : ∀ P ∈ f, P.Over F)
    (sep : (f : Set Site).Pairwise (fun P Q => Site.dist v P Q = 1))
    (total : (∑ P ∈ f, a.frac i (D P)) ≤ 1) :
    (spot B v).len (f.sup (fun P => sp (spot B v) x y (s.M a I i P (D P) w))).obj =
      (y - x) * ((s.S a I w).rank * ∑ P ∈ f, a.frac i (D P)) := by
  have g := (s.sp_indep v prime h a I w i f D over sep total).rk_sup Arith.rk_sb_bot
  simp only [sp, Arith.Specialization.rk_sp,s.rank_M,← Finset.mul_sum] at g
  rw [Arith.width,max_eq_left (sub_nonneg.mpr h),mul_assoc] at g
  rw [Arith.Place.len,div_eq_iff (spot B v).weight_pos.ne',mul_comm]
  exact g

end

theorem packet_laws [ETape.StructureAPI] : s.J.Laws where
  toMonomial := s.monomial
  mono a I w i P _ _ h := s.mono a I i P h w
  rational a I := s.rational a I
  rank a I w f P d := s.rank a I f P d w
  res a _ _ w i P d h := s.restriction a i P d h w
  rad p a I _ _ i P d h := s.M_invariant a I i P d p h
  proj := s.projection
  left {a b c i f g} I w h :=
    s.kernel g i .origin h.right_eq (by simp [Slice.dropAt,h.right_lo])
      (by exact_mod_cast h.sum) I w
  right {a b c i f g} I w h :=
    s.kernel f i .infinity h.left_eq (by simp [Slice.dropAt,h.left_hi])
      (by rw [add_comm]; exact_mod_cast h.sum) I w
  mds := s.mds
  sp_mds v _ _ a I w i f D prime h := s.sp_mds v prime h a I w i f D
  cross a _ _ w _ _ i _ _ d prime h g := s.cross prime a h i g d w
  slab v _ _ a I w i _ _ _ _ _ prime h p q c _ le dur := s.slab v prime h a I i p q c le dur w
  cheap _ a I w f P d hp := s.cheap a I f P d hp w

theorem finish [ETape.StructureAPI] [ETape.MapTheory]
    (k : Loom B) (T : k.Triangles) (h : k.Has T)
    (hc : ∀ a, (k.spindle a).Closes B.pal Set.univ a.mult) :
    ∃ p : k.Packets, (k.jets p).Laws :=
  let t : Stock B := ⟨k,T,h,hc,maps_of h.toValid hc⟩
  ⟨t.packets,t.packet_laws⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock
