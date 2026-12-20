module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Act
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Still
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Roll

/-!
# Producing protocols

Last case: X-caption trade. One windy act per lane in the tray.
Lane claims assure copying that lane's y-letter, so the full
wind covers the complete tray output.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

open NumberField
variable {G : Gala c} {s : ℝ} {K : NF}

namespace Pass

variable (a : Slide)

section
variable (x : ξ → 𝓞 K) (y : Ω → 𝓞 K) (s : ℝ)

def wind : Wind Ω ξ :=
  ⟨Unit, fun _ => ⟨𝓞 K, x, y, s • a.site 1, s • a.f⟩⟩

lemma cover {i j} (h : (wind a x y s).Matches i j) : y i = y j := h ()

lemma anchor :
    (wind a x y s).xs D p 0 = badge D p (s • a.site 1) x := by
  simp [Wind.xs,wind,Gust.atPos]

lemma back_eq :
    (wind a x y s).ys D p (-1) = badge D p (s • (a.site 1 - a.f)) y := by
  simp [Wind.ys,wind,Gust.atPos,sub_eq_add_neg]

lemma base_eq :
    (wind a x y s).ys D p 0 = badge D p (s • a.site 1) y := by
  simp [Wind.ys,wind,Gust.atPos]

lemma launch_eq (r) :
    (wind a x y s).launch D p r = badge D p (r • core) y := by
  simp [Wind.launch,wind]

lemma mix_eq :
    (wind a x y s).mixes D p 1 =
    stash (a.mix D p s (x ∘ Prod.snd) (y ∘ Prod.fst)) := by
  simp [Wind.mixes,wind,Gust.atPos,Gust.mix,Slide.mix,stash_stamp]

end

section
open Sketch
variable (x : ξ → 𝓞 K) (y : α → 𝓞 K)

def program : Sketch F α ξ :=
  notes F ![letter (a.site 1) x,
            letter (a.site a.κ) x,
            ⟨a.site 1,𝓞 K,y ∘ Prod.fst⟩,
            ⟨a.site 1 + a.f,𝓞 K,x ∘ Prod.snd + y ∘ Prod.fst⟩]

lemma separate {i j} (h : (program (F:=F) a x y).Blurs i j) :
    x i = x j :=
  letter_eq _ h (a.site 1) x 0 rfl

lemma zero_charge : (program (F:=F) a x y).charge = 0 :=
  notes_charge _

lemma submit_eq (P : Package D F α) (v t) :
    (program a x y).submit P v t =
    stash (a.bundle D v.1 t (x ∘ Prod.snd) ((y ∘ P.read) ∘ Prod.fst)) := by
  rw [program, notes_submit, Fin.sum_univ_four]
  rfl

end

variable [BranchAPI] [SlideAPI] [Finite ξ] [Nonempty ξ]
variable {a} (σ : K →+* F) (f : ξ → OAI.NumberTheory.HeckeWeil.Tile.Box K a.side)
variable {v : Tape.Local F A}

lemma hold (ha : a.Valid) (hK : Tape.FieldOK K) (hs : 0 < s) :
    Play.glance true v (Play.pull f (Play.xray c s K σ a)) +
      badge c.deck v.val.1 (s • a.site 1) (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) ≤
      Play.glance true v (Play.pull f (Play.xray c s K σ a)) := by
  rw [Play.glance_eq, Play.get_pull, Play.pre_xray _ hs K hK σ ha, factor, cut,
    leg_rule, ← stash_stamp, ← map_add, stash_le]
  have := hK.gal
  have h := SlideAPI.licit a ha hs zero_lt_one
  exact (free_iff.mpr ((branchLaw c.deck.frm (v.val.2.comp σ)).stamp _ _ _ h)).more _

lemma grab_eq (ha : a.Valid) (hK : Tape.FieldOK K) (hs : 0 < s)
    (l) (P : Package c.deck F α) :
    grab (Prod.snd (α:=P.Ω))
      (Play.glance l v (Play.pull f (Play.xray c s K σ a))) =
    stash (a.leg c.deck (v.val.2.comp σ) (factor s l) (cut a.κ l)
      ((OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) ∘ Prod.snd)) := by
  rw [Play.glance_eq, Play.get_pull, grab_stash, pre_pre, Play.pre_xray _ hs K hK σ ha]
  rfl

variable {short long back fwd : ℝ}

omit [BranchAPI] [SlideAPI] [Finite ξ] [Nonempty ξ] in
lemma y_deals (hs : 0 < s)
    (dvd : v.val.1.val ^ a.m ∣ a.side)
    (rates : a.Rates K c.deck short long back fwd)
    (P : Package c.deck F α)
    (x : ξ → 𝓞 K)
    (y : P.Ω → 𝓞 K) (fit : Fits a.wide y)
    (paid : Paid c.deck (v.val.2.comp σ) a.m a.cone a.zone (P.state v.val) y) :
    Deal (crate P v.val)
      ((wind a x y s).ys c.deck v.val.1 (-1)) 0 (s*back) ∧
    Deal (crate P v.val)
      ((wind a x y s).launch c.deck v.val.1 (s*runup a.u))
      ((wind a x y s).ys c.deck v.val.1 0) (s*fwd) := by
  obtain ⟨hb,hf⟩ := rates.copies _ dvd hs _ y fit paid
  rw [back_eq, launch_eq, base_eq, ← stash_stamp, ← stash_stamp, ← stash_stamp]
  refine ⟨?_, Deal.of_haze hf⟩
  rw [← map_zero stash]
  apply Deal.of_haze
  rw [map_zero, add_zero]
  exact hb

variable [DigitAPI]

lemma lane_deals (ha : a.Valid) (hK : Tape.FieldOK K) (hs : 0 < s)
    (dvd : v.val.1.val ^ a.m ∣ a.side)
    (rates : a.Rates K c.deck short long back fwd)
    (P : Package c.deck F α) (y : α → 𝓞 K) (fit : Fits a.wide y)
    (paid : Paid c.deck (v.val.2.comp σ) a.m a.cone a.zone (P.state v.val) (y ∘ P.read)) :
    ∃ z, Act.Deals P G s (runup a.u) v
      ⟨program a (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) y, wind a (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) (y ∘ P.read) s,
        short,long,back,fwd⟩
      (Play.glance false v (Play.pull f (Play.xray c s K σ a)))
      (Play.glance true v (Play.pull f (Play.xray c s K σ a))) z := by
  obtain ⟨hb,hf⟩ := y_deals σ hs dvd rates P (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) _ (fit.comp P.read) paid
  have := hK.gal
  have estimates (t : ℝ) (ht : 0 < t) :=
    rates.coupled _ dvd ht _ ((OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) ∘ Prod.snd) _
      (((fits_read K _).comp f).comp Prod.snd) ((fit.comp P.read).comp Prod.fst)
      (paid.pre Prod.fst)
  refine ⟨_,fun _ => Discount.refl _,?_,?_,?_,hb,hf⟩
  · dsimp only
    rw [anchor]
    exact hold σ f ha hK hs
  · dsimp only
    rw [submit_eq, grab_eq σ f ha hK hs _ P, factor, cut]
    have e := (estimates 1 zero_lt_one).1
    rw [one_mul] at e
    exact Deal.of_haze e
  · dsimp only
    rw [mix_eq, submit_eq, grab_eq σ f ha hK hs _ P, factor, cut, ← map_add]
    have e := (estimates s hs).2
    rw [add_assoc, ← map_add] at e
    exact Deal.of_haze e

variable [Fintype (Tape.Local F A)]

lemma lane (ha : a.Valid) (hK : Tape.FieldOK K) (hs : 0 < s)
    (dvd : ∀ p ∈ A, p.val ^ a.m ∣ a.side)
    (rates : a.Rates K c.deck short long back fwd)
    (P : Package c.deck F α) (y : α → 𝓞 K) (fit : Fits a.wide y)
    (paid : ∀ v : FinPlace F,
      Paid c.deck (v.2.comp σ) a.m a.cone a.zone (P.state v) (y ∘ P.read)) :
    Wins P G s (runup a.u) (Play.pull f (Play.xray c s K σ a))
      (fun i j => f i = f j) (fun i j => y (P.read i) = y (P.read j))
      (2 * runup a.u * a.quota K + 2 * a.loss) := by
  refine ⟨_,?_,?_,?_,fun v =>
    lane_deals σ f ha hK hs (dvd _ v.property) rates P y fit (paid _)⟩
  · intro i j h
    exact OAI.NumberTheory.HeckeWeil.Tile.read_inj (separate (F:=F) a (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) y (i:=i) (j:=j) h)
  · intro i j h
    exact cover a (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) (y ∘ P.read) s (i:=i) (j:=j) h
  · simpa only [Act.fee,zero_charge,zero_div,add_zero] using rates.sum

end Pass

variable [BranchAPI] [DigitAPI]

lemma Reserves.paid {P : Package D F α} {Q : Package D F β} {f : α → β}
    [IsGalois ℚ K]
    (h : Reserves P Q f)
    {v : FinPlace F} {σ : K →+* Cp v.1} {m cone band} {y : β → 𝓞 K}
    (t : Paid D σ m cone band (Q.state v) (y ∘ Q.read)) :
    Paid D σ m cone band (P.state v) ((y ∘ f) ∘ P.read) := by
  obtain ⟨g,read,extra⟩ := h
  rw [Function.comp_assoc, ← read, ← Function.comp_assoc]
  exact (t.pre g).more (.of_forall (extra v))

variable [SlideAPI]
variable [Fintype (Tape.Local F A)]

lemma Rehearsed.xray (hs : 0 < s)
    (K : NF) (hK : Tape.FieldOK K) (σ : K →+* F)
    (a : Slide) (ha : a.Valid)
    (dvd : ∀ p ∈ A, p.val ^ a.m ∣ a.side)
    (o : Offer) (offer : Available G.prizes σ a.m a.cone a.zone a.wide o) :
    Rehearsed G s (runup a.u) (Play.xray c s K σ a) Eq (a.fee K c.rhythm.mass o) := by
  refine ⟨o.len,o.pos,?_⟩
  intro k hk hd ξ _ _ f
  have : NeZero k := ⟨hk.ne'⟩
  have := hK.gal
  obtain ⟨t,te,th⟩ := offer (Fin k) (by simpa)
  obtain ⟨_,_,_,_,rates⟩ := SlideAPI.rates a ha K c.deck
  refine ⟨⟨_,t.pkg,t.ok⟩,?_⟩
  intro α P g e
  refine (Wins.sum (fun i => Pass.lane (G:=G) σ (f i) ha hK hs dvd rates P
    (t.y i ∘ g) ((t.fits i).comp g) (fun v => e.paid (t.paid v i)))).mono
    (fun _ _ => id) (fun _ _ h => t.inj (funext h)) ?_
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, Slide.fee, packageFee, te, th,
    Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma Trade.rehearse [WardAPI] [Finite ξ] [Nonempty ξ] {u : ℝ} {x : Play c ξ} {R b}
    (hs : 0 < s) (trade : Trade G s u x R b) :
    Rehearsed G s (runup u) x R b := by
  induction trade with
  | bonus => exact .bonus _
  | tell => exact .tell ..
  | hit hk o d hq hd x => exact .hit hk o d hq hd x
  | duo hk o d e => exact .duo hk o d e
  | xray K hK σ a ha hu dvd o offer =>
    rw [← hu]
    exact .xray hs K hK σ a ha dvd o offer
  | add _ _ h h' => exact h.add h'
  | mono _ hr hb h => exact h.mono hr hb
  | pull f _ h => exact h.pull f

public theorem produce [WardAPI] : ProduceAPI := by
  constructor
  intros
  rename_i hs _ trade
  exact (trade.rehearse hs).victory

end OAI.NumberTheory.BSD.RADCOM.CT
