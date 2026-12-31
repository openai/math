module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Spring

/-!
# Reading price on an ordinary page at either end

Ordinary page: use the ambient coin to pull the ticket.
On this page incidence with the chart reduces *exactly* to
incidence with the bill. Thus we control price discrepancy
at D/endpoint by the two errors of realizing a shared offer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Stripe

open LatticeModifications Icarus Supply Yard Coat Filter
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}]

section

variable (q : Boat) (w : Height)

private abbrev native :=
  q.inD.toAF.seq (q.D.eye w).eval

private abbrev shard :=
  q.inE.toAF.seq (q.E.eye w).eval

private lemma stain {X Y : q.N₀} (f : Mor X Y) (p) :
    q.wash w _ (((native q w).map f).pull p) ≤
      ((shard q w).map f).pull (q.wash w _ p) := by
  have h := q.follows w (q.ok_raw w f)
  rw [q.sp_raw] at h
  exact h.pull _

private lemma stain_eq {X Y : q.N₀} {f : Mor X Y} (h : f.IsIso) (p) :
    ((shard q w).map f).pull (q.wash w _ p) =
      q.wash w _ (((native q w).map f).pull p) := by
  refine le_antisymm ?_ (stain q w f p)
  obtain ⟨j,left,right⟩ := h
  have u := stain q w j (((native q w).map f).pull p)
  erw [← Mor.seq_pull, ← AF.map_seq, right, AF.map_aid, Mor.aid_pull] at u
  refine (((shard q w).map f).pull_mono u).trans ?_
  rw [← Mor.seq_pull, ← AF.map_seq, left, AF.map_aid, Mor.aid_pull]
  exact le_rfl

private lemma wash_dist {X : q.N} (p p') :
    dist (q.wash w X p) (q.wash w X p') ≤ dist p p' := by
  have h := (q.wash w X).rdist_le p p'
  rw [q.scale, one_mul] at h
  exact h

private lemma ship_gap (X : q.N) (p p' : q.Bags w X) :
    Tendsto (fun i => gap (p i) (p' i)) q.U.f
      (𝓝 (gap (q.ship w X p) (q.ship w X p'))) := by
  have h := ((q.ferry w).size X p).sub ((q.ferry w).size X (fun i => p i ⊓ p' i))
  rw [(q.ferry w).inf] at h
  exact h

private lemma ship_budget (X : q.N) (p p' : q.Bags w X) :
    ∀ᶠ i in q.U.f, dist (q.ship w X p) (q.ship w X p') ≤ 2 * dist (p i) (p' i) := by
  let z := dist (q.ship w X p) (q.ship w X p')
  rcases (show 0 ≤ z from dist_nonneg).eq_or_lt with e | hz
  · change ∀ᶠ i in q.U.f, z ≤ _
    rw [← e]
    exact .of_forall fun _ => mul_nonneg (by norm_num) dist_nonneg
  have a : Tendsto (fun i => dist (p i) (p' i)) q.U.f (𝓝 z) :=
    (ship_gap q w X p p').add (ship_gap q w X p' p)
  exact (a.eventually (lt_mem_nhds (half_lt_self hz))).mono
    fun _ h => (div_lt_iff₀' (by norm_num : (0:ℝ) < 2)).mp h |>.le

private lemma ferry_eq {X Y : q.N₀} (f : Mor X Y) (p : q.Bags w Y) :
    ((shard q w).map f).pull (q.ship w _ p) =
      q.ship w X (fun i => ((q.A.eye w).map (q.rawA f i)).pull (p i)) := by
  refine Eq.symm (((q.ferry w).pull X Y _ p).trans ?_)
  rw [(q.ferry w).raw]
  rfl

omit [Wires.ExtensionKit] in
private lemma dist_iso {C : Ac} [Abel C] [Measured C] {X Y : C}
    {f : Mor X Y} (h : f.IsIso) (p p') :
    dist p p' ≤ dist (f.pull p) (f.pull p') := by
  obtain ⟨j,_,e⟩ := h
  simpa only [← Mor.seq_pull, e, Mor.aid_pull] using j.dist_pull_le (f.pull p) (f.pull p')

private lemma line_budget {X Y : q.N₀} {f : Mor X Y} (h : f.IsIso)
    {p : Sb (q.dv w X)} {p' : q.Bags w X}
    (shared : q.wash w X p = q.ship w X p')
    (b : Sb (q.dv w Y)) (b' : q.Bags w Y) :
    ∀ᶠ i in q.U.f,
      dist (q.wash w Y b) (q.ship w Y b') ≤
        dist p (((native q w).map f).pull b) +
          2 * dist (p' i) (((q.A.eye w).map (q.rawA f i)).pull (b' i)) := by
  filter_upwards [ship_budget q w X p'
    (fun i => ((q.A.eye w).map (q.rawA f i)).pull (b' i))] with i hi
  refine (dist_iso ((shard q w).map_isIso h) ..).trans ?_
  erw [stain_eq q w h, ferry_eq q w]
  refine (dist_triangle _ (q.wash w X p) _).trans (add_le_add ?_ ?_)
  · erw [dist_comm]; exact wash_dist q w ..
  · rw [shared]; exact hi

end

section
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    (x : Costume E S) (a : S.Record) (T : Tray) (A : Tokens)

    {C : Ac.{0}} [Abel C] (F : AF x.B.N C)

abbrev tag (b : Sb (F ((x.gear a).v (deg A)))) :=
  (F.map (x.billAt a T A)).pull b

variable {x a T A} [JacketKit] [Dust.ChartKit]

omit [Wires.ExtensionKit] in
lemma tag_eq (e : E.On) (r : x.Ready) (s : a.Sound) (m : a.tray = T)
    (j : x.Jacket a T) (h : A ⊆ T.kit.tokens) (p : A.Plain)
    (b : Sb (F ((x.gear a).v (deg A)))) :
    tag x a T A F b =
      (F.map (x.wire.map (coin E T A))).pull ((j.coat.cameo F (deg A)).pull b) := by
  erw [Coat.cameo_pull, ← Mor.seq_pull, ← F.map_seq, coin_billAt e r s m j h p,
    F.map_seq, Mor.seq_pull, (j.coat.cameo_mono ..).pull_push]

end

open Place

variable [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
    {t : Timbral m} {s : g.Shop} {x : Host l y}
    (r : t.Twin s x) (w : Height) (A : Tokens)

abbrev pricedD (b : r.fleet.FareD w (deg A)) :=
  tag (t.costume s x) r.d r.T A (r.D.eye w).eval b
abbrev pricedA (b : r.fleet.FareA w (deg A)) (j) :=
  tag (m.costume r.polished s) (r.n j) r.T A (r.A.eye w).eval (b j)

abbrev note : r.fleet.N₀ := r.fleet.reed (g.costumer.currency r.T A)
abbrev flip : Mor (note r A) (r.fleet.coeff (deg A)) :=
  r.fleet.reed.map (coin g.costumer r.T A)

variable [JacketKit] [Dust.ChartKit] {A}

lemma budget
    (on : g.costumer.On)
    (D : (t.costume s x).Ready)
    (E : (m.costume r.polished s).Ready)
    (d : r.d.Sound) (a : ∀ j, (r.n j).Sound)
    (T : r.d.tray = r.T) (U : ∀ j, (r.n j).tray = r.T)
    (h : A ⊆ r.T.kit.tokens) (p : A.Plain)
    (b : r.fleet.FareD w (deg A)) (c : r.fleet.FareA w (deg A))
    (P : Sb (r.fleet.dv w (note r A))) (Q : r.fleet.Bags w (note r A))
    (share : r.fleet.wash w _ P = r.fleet.ship w _ Q) :
    ∀ᶠ j in x.2.V.f,
      dist (r.priceD w _ b) (r.priceA w _ c) ≤
        dist P (pricedD r w A b) + 2 * dist (Q j) (pricedA r w A c j) := by
  have i : (flip r A).IsIso :=
    r.fleet.reed.map_isIso (coin_iso on (T ▸ d.names) h p)
  filter_upwards [line_budget r.fleet.toBoat w i share
    ((r.fleet.cameoD w _).pull b) (fun j => (r.fleet.cameoA w _ j).pull (c j))] with j hj
  change (_ : ℝ) ≤ _
  dsimp only [pricedD, pricedA]
  erw [tag_eq _ on D d T r.JD h p, tag_eq _ on E (a j) (U j) (r.JA j) h p]
  exact hj

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Stripe
