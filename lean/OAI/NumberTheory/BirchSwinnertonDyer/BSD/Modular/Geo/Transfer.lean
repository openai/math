module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.LocalMatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches.MatchGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.BadOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Results

/-!
# Bad-level transfer via the Kummer dictionary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {p q : Nat.Primes} {t : Packet p} {m : ℕ}

namespace Matches

section I

variable {s : Stage q} {x : H t} {y : Kummer m s.I}
variable (h : Matches x y) (hm : Power p m)

include h hm

lemma fast : Matches (fast q x) (Bad.fast (localGal q s.I) y) := by
  rw [fast_apply, Bad.fast_apply, map_localGal]
  have k := h.galAt hm s.markedI (Fq q ^ 4)
  rw [map_pow] at k
  exact k.sub (h.nsmul _)

lemma Tr_new (hx : NewAt q x) : s.Tr y = 0 ∧ s.Tr (s.W y) = 0 :=
  ⟨(h.Tr.iff_zero hm).mp hx.2, (h.W.Tr.iff_zero hm).mp hx.3⟩

end I

section F

variable {s : Stage q} {x : H t} {y : Kummer m s.F}
variable (h : Matches x y)

include h

lemma fixedAtF : FixedAt q (LocalLevel.ball q 1) x := by simpa using h.fixed.here q

lemma actF_pow (g : GL2 (ZMod q)) (i : ℕ) :
    Matches (hereF q g ^ i • x) (s.actF (g ^ i) y) := by
  rw [← h.fixedAtF.hereF_pow]
  exact h.actF _

lemma delta_inv (τ : Gq q) :
    Matches ((delta q τ)⁻¹ • x) (s.actF (GL2.diag 1 (tameCyclo q τ)) y) := by
  have e := h.fixedAtF.hereF_diag x.central 1 (tameCyclo q τ)
  rw [one_mul] at e
  rw [delta, ← h.fixedAtF.hereF_inv, GL2.inv_diag, inv_one, ← e]
  exact h.actF _

variable (hm : Power p m)
include hm

lemma diamond (τ : Gq q) :
    Matches (diamond (loc q τ) (delta q τ) x)
      (Bad.diamond s.deckF (localGal q s.F τ) (tameCyclo q τ) y) := by
  rw [diamond_apply,Bad.diamond_apply,map_localGal,map_localGal]
  have e := (h.galAt hm s.markedF τ).sub (h.delta_inv τ)
  exact (e.galAt hm s.markedF τ).sub (e.actF _)

lemma uFixed (hx : FixedAt q (proIw q) x) :
    Bad.UFixed s.deckF y :=
  fun _ => ((h.actF _).iff_eq h hm).mp ((fixedAt_proIw_iff.mp hx).2 _)

lemma super (hx : Super q x) : Bad.Super s.deckF y :=
  fun _ => ((Matches.sum (fun _ _ => h.actF _)).iff_zero hm).mp ((Super.iff.mp hx).2 _)

lemma loc_pow (τ : Gq q) (i : ℕ) :
    Matches (loc q τ ^ i • x) (Kum.map ((localGal q s.F τ)^i) y) := by
  rw [← map_pow,← map_pow,map_localGal]
  exact h.galAt hm s.markedF _

end F
end Matches

namespace Transfer

section F

private lemma full {τ : Gq q} (ht : IsTameGen τ) :
    ∃ n, Singer n ∧ ∀ s : Stage q,
      Bad.FGeo s.deckF (localGal q s.F τ) (tameCyclo q τ) n := by
  obtain ⟨n,hn,h⟩ := Bad.singer_geoF ht
  exact ⟨n,hn,fun s => h s _ (s.angles.outer ht.mem)⟩

variable {τ : Gq q} (ht : IsTameGen τ) (hne : q ≠ p)
include ht hne

theorem diamond_sq {x : H t} (hx : FixedAt q (proIw q) x) :
    diamond (loc q τ) (delta q τ) (diamond (loc q τ) (delta q τ) x) = 0 := by
  obtain ⟨_,_,f⟩ := full ht
  obtain ⟨s,m,y,hm,h⟩ := matchF (hx.mono ball_le_proIw)
  exact (((h.diamond hm τ).diamond hm τ).iff_zero hm).mpr
    ((f s).square (hm.primeTo hne) (h.clean hm s.markedF) (h.uFixed hm hx))

theorem super_relations (t : Packet p) :
    ∃ n, Singer n ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ x : H t, Super q x →
      m • (∑ i ∈ Finset.range (q.val + 1), loc q τ ^ ((q.val - 1) * i) • x) = 0 ∧
      m • (∑ i ∈ Finset.range (q.val ^ 2 - 1), loc q τ ^ i • hereF q n ^ i • x) = 0 := by
  obtain ⟨n,hn,f⟩ := full ht
  refine ⟨n,hn,Nat.card (Bad.HQ q),Nat.card_pos.ne',fun x hx => ?_⟩
  obtain ⟨s,m,y,hm,h⟩ := matchF hx.fixed
  obtain ⟨a,b⟩ := (f s).sums (hm.primeTo hne) (h.clean hm s.markedF) (h.super hm hx)
  constructor
  · exact (((Matches.sum (fun _ _ => h.loc_pow hm τ _)).nsmul _).iff_zero hm).mpr a
  · exact (((Matches.sum (fun i _ => (h.actF_pow n i).loc_pow hm τ i)).nsmul _).iff_zero hm).mpr b
end F

section I


theorem iw_nil (hne : q ≠ p) {x : H t} (hx : FixedAt q (iw q) x)
    {i j : Gq q} (hi : i ∈ Iq q) (hj : j ∈ Iq q) :
    loc q i • (loc q j • x - x) = loc q j • x - x := by
  obtain ⟨s,m,y,hm,h⟩ := matchI hx
  have k := (h.galAt hm s.markedI j).sub h
  exact ((k.galAt hm s.markedI i).iff_eq k hm).mpr
    ((s.geoI s.angles.inertia).nil (hm.primeTo hne) (h.clean hm s.markedI) i hi j hj)

theorem iw_new (hne : q ≠ p) {x : H t} (hx : NewAt q x) :
    fast q (Frob q • x + weyl q • x) = 0 := by
  obtain ⟨s,m,y,hm,h⟩ := matchI hx.1
  have k := (h.galAt hm s.markedI (Fq q)).add h.W
  have hm' := hm.primeTo hne
  apply ((k.fast hm).iff_zero hm).mpr
  apply (s.geoI s.angles.inertia).graph hm' (k.clean hm s.markedI) (k.centered hm).fixed
  obtain ⟨htr,htr'⟩ := h.Tr_new hm hx
  apply s.angles.all_silent
  · have e := (s.angles.hush_Tr hm' (s.W y)).neg
    rwa [htr',map_zero,(h.centered hm).W_W,neg_sub,sub_zero,add_comm] at e
  · have e := (s.angles.hush_Tr hm' y).neg
    rw [htr,map_zero,neg_sub,sub_zero] at e
    rwa [map_add,(h.centered hm).W_W,← s.galAt_W,add_comm]


private abbrev rapid (q : Nat.Primes) {U : Level} : Kummer m U →+ Kummer m U :=
  Bad.fast (localGal q U)

private lemma rapid_def {U : Level} (x : Kummer m U) :
    rapid q x = Fq q ^ 4 • x - q.val ^ 4 • x := rfl

/-- Clean and central. -/
private structure Fit {U : Level} (x : Kummer m U) : Prop where
  clean : x.Clean ℂ
  centered : x.Centered

namespace Fit

variable {U : Level} {x y : Kummer m U}

private lemma add (h : Fit x) (k : Fit y) : Fit (x+y) :=
  ⟨h.clean.add k.clean, h.centered.add k.centered⟩
private lemma sub (h : Fit x) (k : Fit y) : Fit (x-y) :=
  ⟨h.clean.sub k.clean, h.centered.sub k.centered⟩
private lemma nsmul (h : Fit x) (n : ℕ) : Fit (n • x) :=
  ⟨h.clean.nsmul n, h.centered.nsmul n⟩
private lemma gal (h : Fit x) (σ : Gq q) : Fit (σ • x) :=
  ⟨h.clean.galAt σ, h.centered.galAt σ⟩
private lemma rapid (h : Fit x) : Fit (rapid q x) :=
  (h.gal _).sub (h.nsmul _)

variable {s : Stage q}

private lemma pull {x : Kummer m s.G} (h : Fit x) : Fit (s.pull x) :=
  ⟨h.clean.pullI, h.centered.pullI⟩
private lemma W {x : Kummer m s.I} (h : Fit x) : Fit (s.W x) :=
  ⟨h.clean.W, h.centered.W⟩

end Fit

private def B (q : Nat.Primes) {U : Level} : Kummer m U →+ Kummer m U where
  toFun x := q.val • (Fq q)⁻¹ • x
  map_add' _ _ := by simp [smul_add]
  map_zero' := by simp

private lemma factor {U : Level} {x : Kummer m U} (h : Fit x) :
    ∃ t, Fit t ∧ t - B q (B q t) = rapid q x := by
  refine ⟨Fq q ^ 4 • x + q.val ^ 2 • (Fq q ^ 2 • x),
    (h.gal _).add ((h.gal _).nsmul _), ?_⟩
  have bb (y : Kummer m U) : B q (B q y) = q.val ^ 2 • ((Fq q)⁻¹ ^ 2 • y) := by
    change q.val • (Fq q)⁻¹ • q.val • (Fq q)⁻¹ • y = _
    rw [smul_comm (Fq q)⁻¹ q.val, sq,sq,mul_smul,mul_smul]
  rw [map_add,map_add,map_nsmul,map_nsmul,bb,bb,
      ← mul_smul ((Fq q)⁻¹ ^ 2), ← mul_smul ((Fq q)⁻¹ ^ 2)]
  have e : (Fq q)⁻¹ ^ 2 * Fq q ^ 4 = Fq q ^ 2 := by group
  rw [e,inv_pow,inv_mul_cancel,one_smul, ← mul_smul (q.val ^ 2), ← pow_add,rapid_def]
  abel

private lemma system {U : Level} {y z : Kummer m U} (hy : Fit y) (hz : Fit z) :
    ∃ a b, Fit a ∧ Fit b ∧ a + B q b = rapid q y ∧ b + B q a = rapid q z := by
  obtain ⟨u,hu,eu⟩ := factor (q := q) hy
  obtain ⟨v,hv,ev⟩ := factor (q := q) hz
  refine ⟨u - B q v, v - B q u, hu.sub ((hv.gal _).nsmul _), hv.sub ((hu.gal _).nsmul _),
    ?_,?_⟩
  · rw [← eu,map_sub]; abel
  · rw [← ev,map_sub]; abel

variable {s : Stage q}

private lemma rapid_pull (x : Kummer m s.G) : rapid q (s.pull x) = s.pull (rapid q x) := by
  simp [rapid_def,s.galAt_pull]
private lemma rapid_W (x : Kummer m s.I) : rapid q (s.W x) = s.W (rapid q x) := by
  simp [rapid_def,s.galAt_W]

private lemma hush_diff (hm : ¬ q.val ∣ m) {x : Kummer m s.I} {y : Kummer m s.G}
    (hx : s.Hush (x - s.pull y))
    {a b} (hab : a + B q b = rapid q y) :
    s.Hush (rapid q x - (s.pull a + s.W (s.pull b))) := by
  have d : s.Hush (rapid q (x - s.pull y)) :=
    (hx.galAt _).sub (hx.nsmul _)
  rw [map_sub, rapid_pull,← hab,map_add] at d
  have e : s.Hush (s.W (s.pull b) - s.pull (B q b)) := s.angles.hush_W' hm b
  convert d.sub e using 1
  abel


/-- If the plus components of `x` and `Wx` lift to spherical classes,
then `fast (fast x)` is old. -/
private lemma old (hm : ¬ q.val ∣ m) {x : Kummer m s.I} {y z : Kummer m s.G}
    (hx : Fit x) (hy : Fit y) (hz : Fit z)
    (hxy : s.Hush (x - s.pull y)) (hxz : s.Hush (s.W x - s.pull z)) :
    ∃ a b, Fit a ∧ Fit b ∧ s.pull a + s.W (s.pull b) = rapid q (rapid q x) := by
  obtain ⟨a,b,ha,hb,ea,eb⟩ := system (q := q) hy hz
  refine ⟨rapid q a,rapid q b,ha.rapid,hb.rapid,?_⟩
  have fit := (hx.rapid (q := q)).sub (ha.pull.add hb.pull.W)
  rw [← rapid_pull,← rapid_pull,← rapid_W,← map_add, eq_comm, ← sub_eq_zero, ← map_sub]
  apply (s.geoI s.angles.inertia).graph hm fit.clean fit.centered.fixed
  apply s.angles.all_silent
  · exact hush_diff hm hxy ea
  · rw [map_sub,map_add, hb.pull.centered.W_W, ← rapid_W, add_comm]
    exact hush_diff hm hxz eb

private lemma center_lift (hm : ¬ q.val ∣ m) {x : Kummer m s.I} {y : Kummer m s.G}
    (hx : x.Centered) (cy : y.Clean ℂ) (h : s.Hush (x - s.pull y)) : Fit y := by
  refine ⟨cy,Kum.centered_iff.mpr (fun z => ?_)⟩
  apply sub_eq_zero.mp
  apply s.angles.hush_detect s.good hm
    ((cy.linear _ (centerDeck _ z).commutes).sub cy)
  have e : Kum.map (centerDeck s.I z) (s.pull y) = s.pull (Kum.map (centerDeck s.G z) y) :=
    s.deck_pull ..
  have d := h.center z
  rw [map_sub, hx.fixed,e] at d
  rw [map_sub]
  convert h.sub d using 1
  abel

private lemma mazur_class (hm : ¬ q.val ∣ m) {τ : Gq q} (ht : IsTameGen τ)
    {x : Kummer m s.I} (hx : Fit x) (he : τ • x = x)
    (g : G) (hg : g ∈ Subgroup.normalizer s.I.sub) (hc : Commute g (weyl q))
    (pins : Bad.Pins q (j s.I) (deck g hg)) :
    ∃ a b, Fit a ∧ Fit b ∧
      s.pull a + s.W (s.pull b) = rapid q (rapid q (Kum.map (deck g hg) x - x)) := by
  have hd : Fit (Kum.map (deck g hg) x - x) :=
    Fit.sub ⟨hx.clean.deck g hg,hx.centered.deck g hg⟩ hx
  obtain ⟨y,cy,hy⟩ := (s.geoI s.angles.inertia).lift s.angles.plus ht pins (localGal_deck τ g hg) hm hx.clean he
  have hw : τ • s.W x = s.W x := by rw [s.galAt_W,he]
  obtain ⟨z,cz,hz⟩ := (s.geoI s.angles.inertia).lift s.angles.plus ht pins (localGal_deck τ g hg) hm hx.W.clean hw
  have hz' : s.Hush (s.W (Kum.map (deck g hg) x - x) - s.pull z) := by
    rw [map_sub,← s.deck_W hg hc]
    exact hz
  exact old hm hd (center_lift hm hd.centered cy hy)
    (center_lift hm hd.W.centered cz hz') hy hz'

theorem mazur_diff (hne : q ≠ p) {τ : Gq q} (ht : IsTameGen τ) {x : H t}
    (hx : FixedAt q (iw q) x) (he : loc q τ • x = x)
    {l : Nat.Primes} (hl : l ≠ q) {g : GL2 ℤ_[l]} (hg : g.det = 1) :
    ∃ y z, FixedAt q ⊤ y ∧ FixedAt q ⊤ z ∧
      y + weyl q • z = fast q (fast q (hereK l g • x - x)) := by
  obtain ⟨s,m,y,hm,h⟩ := matchI hx
  obtain ⟨a,b,ha,hb,e⟩ := mazur_class (hm.primeTo hne) ht
    ⟨h.clean hm s.markedI,h.centered hm⟩ (((h.galAt hm s.markedI τ).iff_eq h hm).mp he)
    _ (s.away_normal hl g) (Stage.away_commute hl g) (s.angles.pins s.good hl g hg)
  obtain ⟨c,d,hc,hd,e⟩ := ((((h.deck _ (s.away_normal hl g)).sub h).fast hm).fast hm).lift_old
    hm s.IG s.normal_w ha.centered hb.centered e
    ((dictionary hm s.markedG).left ha.clean)
    ((dictionary hm s.markedG).left hb.clean)
  exact ⟨c,d,by simpa using hc.here q, by simpa using hd.here q, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Transfer.I
