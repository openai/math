module

public import OAI.ArithmeticGeometry.Langlands.Pack.World
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
import OAI.ArithmeticGeometry.Langlands.Pack.FF.Atlas.Volley
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Ruling out function-field worlds

Once caps are in force, choose a tall prime whose height thus comes
mostly from residual letters (where cap zero). Already impossible
in the tight case. Otherwise a single-station volley, using that
whole residual packet.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
namespace Atlas

open Analysis.Langlands NumberTheory.Langlands
open Real Filter Finset

variable {K k E : Type} [NontriviallyNormedField K] [Field k] [Field E]
    [Algebra (RatFunc k) E] (a : Atlas k E)

def Safe (tight : Prop) (A : ℕ) (d : Tokens (Letter k)) (Q : Finset (Letter k))
    (y : E) : Prop :=
  a.Light y A ∧ ∀ i x, tight ∨ x ∈ Q → a.tag y i x ≤ d x

def Fenced (t : Seq E) (tight : Prop) (A : ℕ) (d : Tokens (Letter k))
    (Y : Ports) (r : ℝ) : Prop :=
  ∀ Q : Finset (Letter k), (Q.card:ℝ) ≤ exp r →
    ∃ exc : Ports, mass exc ≤ exp (-r) ∧
      ∀ p ∈ Y, p ∉ exc → a.Safe tight A d Q (t p 1)

variable {a} {tight : Prop} {N : ℕ} {t : Seq E} {b : PhaseBase K} {s : Seq K}

theorem residual {A : ℕ} {d : Tokens (Letter k)} {y : E}
    (safe : a.Safe tight A d d.support y)
    (high : max (A : ℝ) (2*(tariff k).cost d) < a.H y) :
    ¬tight ∧ ∃ (i : a.ι) (g : Tokens (Letter k)),
      Packet g (a.tag y i) ∧ Disjoint d.support g.support ∧
      0 < (form g).natDegree ∧ a.H y ≤ 2 * (form g).natDegree := by
  obtain ⟨i,-,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => ht (a.coord i y))
  change a.H y = max _ _ at hi
  have top : a.H y = (a.coord i y).denom.natDegree := by
    have tall : A < a.H y := by exact_mod_cast lt_of_le_of_lt (le_max_left ..) high
    have weak := safe.1 i
    omega
  let e := a.tag y i
  have value : (tariff k).cost e = a.H y :=
    (cost_den _).trans (congrArg Nat.cast top.symm)
  have tall := lt_of_le_of_lt (le_max_right ..) high
  have dp := (tariff k).nonneg d
  constructor
  · intro ti
    have ed : e ≤ d := fun x => safe.2 i x (.inl ti)
    linarith only [(tariff k).mono ed, value, tall, dp]
  · have split : e ≤ outside d e + d :=
      localize_tokens le_rfl (fun x hx => safe.2 i x (.inr hx))
    have h := (tariff k).mono split
    rw [value, map_add, cost_eq] at h
    have dj := outside_disjoint d e
    refine ⟨i, outside d e, fun x hx => ?_, dj, ?_, ?_⟩
    · exact outside_off (fun h => disjoint_left.mp dj h hx)
    · exact_mod_cast show (0:ℝ) < (form (outside d e)).natDegree by
        linarith only [h, tall, dp]
    · exact_mod_cast show (a.H y:ℝ) ≤ 2*(form (outside d e)).natDegree by
        linarith only [h, tall]

theorem fencing
    (cap : Caps Set.univ (a.lev t))
    (cheap : tight → (a.ledger t).Cheap Set.univ) :
    ∃ A d, ∃ (ε : ℝ), 0 < ε ∧ ∀ᶠ T in atTop, a.Fenced t tight A d (window T) (ε*T) := by
  obtain ⟨Z,ε,εp,h⟩ := cap
  simp only [masked_univ] at h
  let L := a.ledger t
  let A := univ.sup (fun i => Z.sup (a.lev t (i,none)))
  let realLetters T := (L.total (window T)).support
  have short : ∀ᶠ T in atTop, tight → ((realLetters T).card : ℝ) ≤ exp (ε/4*T) := by
    by_cases ti : tight
    · have sh : ∀ᶠ T in atTop, ((realLetters T).card : ℝ) ≤ exp (ε/4*T) := by
        apply Growth.atTopReal
        intro U _ ht
        have size : ∀ᶠ T in U.f,
            ((realLetters T).card : ℝ) ≤ 2*L.price (window T) :=
          Eventually.of_forall fun _ => L.r.count _
        have cp := cheap ti _ U _ ht
        simp only [masked_univ] at cp
        growth [ht, εp, size, cp]
      exact sh.mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ hi => (ti hi).elim
  have budget : ∀ᶠ T in atTop,
      a.dim * exp (ε/4*T) * exp (-ε*T) + a.dim * exp (-ε*T) ≤ exp (-(ε/4*T)) := by
    apply Growth.atTopReal
    intro U _ ht
    growth [ht, εp, a.dim_pos]
  refine ⟨A, L.total Z, ε/4, by positivity, ?_⟩
  filter_upwards [short, budget, h] with T sh bud cap
  intro Q hQ

  -- Finite letters: Q unless tight, in which case treat all actual letters.
  obtain ⟨R,rsmall,cover⟩ : ∃ R : Finset (Letter k), (R.card : ℝ) ≤ exp (ε/4*T) ∧
      ∀ x ∈ realLetters T, tight ∨ x ∈ Q → x ∈ R := by
    by_cases ti : tight
    · exact ⟨_, sh ti, fun _ h _ => h⟩
    · exact ⟨_, hQ, fun _ _ h => h.resolve_left ti⟩
  obtain ⟨exc,err,lo⟩ := L.union_bound (window T) Z (exp (-ε*T))
    (fun x => cap (x.1, some x.2)) R

  -- Infinity.
  let v i := violations (window T) (a.lev t (i,none)) Z
  have err' : mass (univ.biUnion v) ≤ a.dim * exp (-ε*T) := by
    refine (mass_biUnion ..).trans ?_
    simpa [dim] using sum_le_card_nsmul univ (fun i => mass (v i)) _
      (fun i _ => cap (i,none))

  refine ⟨exc ∪ univ.biUnion v, ?_, fun p hp good => ⟨fun i => ?_, fun i x hx => ?_⟩⟩
  · refine (mass_union ..).trans ((add_le_add (err.trans ?_) err').trans bud)
    change a.dim * _ * _ ≤ _
    have := a.dim_pos
    gcongr
  · suffices a.lev t (i,none) p ≤ Z.sup (a.lev t (i,none)) from
      this.trans (le_sup (f := fun i => Z.sup (a.lev t (i,none))) (mem_univ i))
    by_contra! e
    exact good (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_violations.mpr ⟨hp,e⟩⟩))
  · by_cases hw : x ∈ realLetters T
    · exact lo p hp (fun he => good (mem_union_left _ he)) i x (cover x hw hx)
    · refine (L.bill_le i hp x).trans ?_
      rw [Finsupp.notMem_support_iff.mp hw]
      exact Nat.zero_le _

variable [CharZero k] [CharZero E] [Algebra k E] [IsScalarTower k (RatFunc k) E]

def wide (T : ℝ) := band (T/16) T

theorem Block.fenced (blk : a.Block b s t tight N) :
    ∃ A d, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T in atTop, a.Fenced t tight A d (wide T) (ε*T) := by
  obtain ⟨A,d,ε,ep,h⟩ := fencing blk.caps blk.cheap
  obtain ⟨t₀,threshold⟩ := eventually_atTop.mp h
  have budget : ∀ᶠ T in atTop,
      (T+1) * exp (-(ε * (T/16))) ≤ exp (-(ε/32*T)) := by
    apply Growth.atTopReal
    intro U _ ht
    growth [ep,ht]
  refine ⟨A, d, ε/32, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (16*t₀), eventually_ge_atTop 0, budget] with T start tp bud
  obtain ⟨grid,cnt,inside,cover⟩ := band_grid one_pos (T/16) T
  intro Q hQ

  have hx : ∀ x ∈ grid, ∃ exc : Ports, mass exc ≤ exp (-(ε * (T/16))) ∧
      ∀ p ∈ window x, p ∉ exc → a.Safe tight A d Q (t p 1) := by
    intro x hx
    have low := (inside x hx).1
    have step := mul_le_mul_of_nonneg_left low ep.le
    have lim : ε/32*T ≤ ε*x := by linarith only [step, mul_nonneg ep.le tp]
    obtain ⟨exc,err,good⟩ := threshold x (by linarith only [low,start]) Q
      (hQ.trans (exp_le_exp.mpr lim))
    exact ⟨exc, err.trans (exp_le_exp.mpr (neg_le_neg step)),good⟩
  choose! exc err good using hx
  refine ⟨grid.biUnion exc, ?_, fun p hp ne => ?_⟩
  · refine (mass_biUnion ..).trans ((sum_le_card_nsmul _ _ _ err).trans (le_trans ?_ bud))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (cnt.trans (max_le (by linarith) (by linarith))) (exp_pos _).le
  · obtain ⟨x,hx,px⟩ := cover p hp
    exact good x hx p (band_mono (by linarith) (by linarith) px)
      (fun he => ne (mem_biUnion.mpr ⟨x,hx,he⟩))

theorem Block.single (blk : a.Block b s t tight N) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ T in atTop,
      ∃ (X : ℝ) (c : Bell) (m : ℕ),
        ¬tight ∧ c.Valid X ∧ a.Volley t tight N c X m ∧ c.w = 1/100 ∧
          T/8 ≤ X ∧ mass c.bad ≤ exp (-(ε*T)) ∧ a.B t X ≤ C*m := by
  obtain ⟨A,d,ε,ep,fence⟩ := blk.fenced
  obtain ⟨δ,C,dp,cp,rob⟩ := a.robust blk.world
  have tall := (a.diverge blk.world).eventually
    (eventually_gt_atTop (C * max (A:ℝ) (2*(tariff k).cost d)))
  have rate : ∀ᶠ T in atTop, exp (-(ε*T)) ≤ δ*T ∧
      (d.support.card:ℝ) ≤ exp (ε*T) ∧ 2*a.B t T ≤ exp (ε*T) := by
    rw [eventually_and, eventually_and]
    refine ⟨?_, ?_, ?_⟩
    · apply Growth.atTopReal
      intro U _ ht
      growth [ep,dp,ht]
    · apply Growth.atTopReal
      intro U _ ht
      growth [ep,ht]
    · apply Growth.atTopReal
      intro U _ ht
      have md := (a.doubles blk.world).poly.moderate
        (fun _ => zero_le_one.trans (a.one_B ..)) ht
      growth [md,ht,ep]
  refine ⟨C*2,ε,by positivity, ep, ?_⟩
  filter_upwards [fence, rob, tall, rate, eventually_ge_atTop (16*N : ℝ)]
    with T fn rt tall' rates tp

  -- Avoid exceptions on the fixed letters; height comes mostly from new ones.
  obtain ⟨exc,err,safe⟩ := fn d.support rates.2.1
  obtain ⟨q,qsrc,good,hq⟩ := rt exc (err.trans rates.1)
  obtain ⟨low,up⟩ := band_bounds qsrc
  have np : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have qw : q ∈ wide T := band_mono (by linarith only [np,tp]) (by linarith only [np,tp]) qsrc
  obtain ⟨nt,i,g,pk,dj,pos,deg⟩ :=
    residual (safe q qw good) ((mul_lt_mul_iff_right₀ cp).mp (tall'.trans_le hq))

  -- Around this station, avoid exceptions on g. These letters
  -- are new so no other levels at all remain there.
  have few : (g.support.card:ℝ) ≤ exp (ε*T) :=
    calc
      _ ≤ 2 * (tariff k).cost g := (tariff k).count _
      _ ≤ 2 * a.B t T :=
        mul_le_mul_of_nonneg_left (((tariff k).mono pk.le).trans
          ((a.tag_cost _ i).trans (a.le_B (band_range qw)))) (by norm_num)
      _ ≤ _ := rates.2.2
  obtain ⟨bad,budget,h⟩ := fn g.support few
  let c : Bell := ⟨1/100,{q},bad⟩
  refine ⟨stamp q,c,(form g).natDegree,nt,?_,?_,rfl,low,budget,?_⟩
  · exact ⟨by norm_num [c], le_rfl, singleton_subset_iff.mpr
      (mem_band.mpr ⟨le_rfl, le_add_of_nonneg_right (by norm_num [c])⟩),
      singleton_nonempty _⟩

  · refine ⟨fun ti => (nt ti).elim, i,_,_,_,layers_packet g pos, ?_, fun p hp => ?_⟩
    · intro p hp
      rw [mem_singleton.mp hp]
      exact pk
    obtain ⟨pb,pok⟩ := mem_sdiff.mp hp
    have pw : p ∈ wide T := by
      have w : c.w = 1/100 := rfl
      exact band_mono (by rw [w]; linarith only [low,tp,np])
        (by rw [w]; linarith only [up,tp,np]) pb
    suffices quiet g (a.coord i (t p 1)) from ⟨Or.inr this, fun _ => this⟩
    refine disjoint_left.mpr fun x hx hxp => ?_
    have pos' : 0 < a.tag (t p 1) i x :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxp)
    have dx : 0 < d x := pos'.trans_le ((h p pw pok).2 i x (Or.inr hx))
    exact disjoint_left.mp dj (Finsupp.mem_support_iff.mpr dx.ne') hx
  · rw [mul_assoc]
    exact ((a.doubles blk.world).mono (band_bounds qw).2).trans
      (hq.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast deg) cp.le))

theorem Block.impossible (blk : a.Block b s t tight N) : False := by
  obtain ⟨C,ε,cp,ep,h⟩ := blk.single
  obtain ⟨X,h⟩ := witness (at_large omega_huge h)
  obtain ⟨c,h⟩ := witness h
  obtain ⟨m,h⟩ := witness h
  obtain ⟨nt,h⟩ := eventually_and.mp h
  obtain ⟨v,h⟩ := eventually_and.mp h
  obtain ⟨vol,h⟩ := eventually_and.mp h
  obtain ⟨w,h⟩ := eventually_and.mp h
  obtain ⟨low,h⟩ := eventually_and.mp h
  obtain ⟨err,height⟩ := eventually_and.mp h
  have hx : Huge (UFrame.omega.cls X) := by growth [low,omega_huge]
  refine blk.noVolley ⟨hx,v,?_,?_⟩ vol (Or.inr ⟨nt.exists.choose_spec,w,?_⟩)
  · growth [hx,w]
  · have pos : ∀ᶠ n in UFrame.omega.f, 0 ≤ mass (c n).bad :=
      Eventually.of_forall fun _ => mass_nonneg _
    growth [err,pos,ep,w,omega_huge]
  · have pos : ∀ᶠ n in UFrame.omega.f, 1 ≤ a.B t (X n) :=
      Eventually.of_forall fun _ => a.one_B ..
    growth [pos,height,cp]

end Atlas

public theorem no_world {K : Type} [NontriviallyNormedField K]
    {b : PhaseBase K} {s : Seq K}
    (no : NoDeep True b s ∨ (NoSpill b s ∧ NoTight b s)) :
    ¬ HasWorld b s := by
  rintro ⟨k,E,_,_,_,_,_,_,_,t,fd,h⟩
  obtain ⟨a⟩ : Nonempty (Atlas k E) := Atlas.exists_atlas
  obtain ⟨_,_,blk⟩ := a.block h no
  exact blk.impossible

end OAI.ArithmeticGeometry.Langlands.Pack.FF
