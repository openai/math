module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ZoneBoard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ShowsEta

/-!
# Single zone test

For a single zone (globe, edge or ordinary pin), labels suffice to detect
equations of operations using keys fitting the zone. For example, two
operations composed of edge operations on different edges between i,j
can be tested on a smaller edge cut (at i,j). Likewise operations on
archimedean pins are tested just on Galois labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : Wrd I} {ps : List (Cut (STw p I))} {d : STw p I}
variable {r : WZone I} {k : WKey I}

namespace Sense

lemma bright_zone (S : Sense R p I) (hr : r.WFAt p) : S.Bright (r.scuts p) := by
  exact Impl.bright_zone S hr

lemma accurate_self (S : Sense R p I) (hr : r.WFAt p) :
    S.Accurate r.Fits (r.scuts p) r.Labels := by
  exact Impl.accurate_self S hr

lemma Shows.display_zone
    {f : Sat (S.slot x (r.scuts p)) (S.slot y (r.scuts p)) d}
    {M : S.TestMat x y} {N : S.TestMatrix x y}
    (h : S.Shows r.Fits f M) (hr : r.WFAt p) (hd : STw.Lit d)
    (he : ∀ g, r.Labels g → M g = N) :
    S.Display f N := by
  exact (S.accurate_self hr).display h hd he

lemma accurate_zone (S : Sense R p I) (hr : r.WFAt p) (h : S.Restr (r.scuts p) ps) :
    S.Accurate r.Fits ps r.Labels :=
  (S.accurate_self hr).restrict (fun _ => S.listens_zone) h

lemma bright_key (S : Sense R p I) (hk : k.WFAt p) :
    S.Bright (k.scuts p) := by
  simpa only [WKey.scuts_zone] using S.bright_zone ((WKey.wfAt_zone ..).mpr hk)

lemma bright_nil (S : Sense R p I) : S.Bright [] :=
  S.bright_zone (WZone.wfAt_glob _)

lemma accurate_key (S : Sense R p I) (hk : k.WFAt p) :
    S.Accurate k.zone.Fits (k.scuts p) k.Labels := by
  have h := S.accurate_self ((WKey.wfAt_zone ..).mpr hk)
  rw [WKey.scuts_zone] at h
  exact h.mono (fun _ h => h) fun _ => (k.labels_zone _).mp

end Sense

namespace WOp

variable {f g : WOp x y}

lemma Ready.display_zone (hf : f.Ready S)
    (hk : ∀ k ∈ f.keys, r.Fits k)
    (hr : r.WFAt p) {N : S.TestMatrix x y}
    (he : ∀ g, r.Labels g → f.testMat p S.n g = N) :
    S.Display (f.eval S (r.scuts p)) N :=
  ((hf.heard_zone hk).shows hk).display_zone hr (hf.wf.lit p) he

namespace Single

lemma shows (hs : f.Single k) (hf : f.Ready S) :
    S.Shows k.zone.Fits (f.eval S (k.scuts p)) (f.testMat p S.n) :=
  (hs.admits hf).shows (hs.fits (WZone.fits_zone _))

lemma eval_eq
    (hf : f.Single k) (hg : g.Single k) (hk : k.WFAt p)
    (rf : f.Ready S) (rg : g.Ready S)
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d)
    (he : ∀ h, k.Labels h → f.testMat p S.n h = g.testMat p S.n h) :
    (f.eval S (k.scuts p)).relax df = (g.eval S (k.scuts p)).relax dg :=
  (S.accurate_key hk).eq ((hf.shows rf).relax df) ((hg.shows rg).relax dg) he

lemma eval_zero (hf : f.Single k) (hk : k.WFAt p) (rf : f.Ready S)
    (he : ∀ h, k.Labels h → f.testMat p S.n h = 0) :
    f.eval S (k.scuts p) = 0 :=
  S.accurate_key hk (hf.shows rf) he

lemma sum_eval_eq_zero {α : Type*} (hk : k.WFAt p)
    (s : Finset α) (f : α → WOp x y) (z : α → ℤ)
    (hf : ∀ i ∈ s, (f i).Single k) (rf : ∀ i ∈ s, (f i).Ready S)
    (df : ∀ i, STw.ofTT p (f i).cost ≤ d)
    (he : ∀ h, k.Labels h → ∑ i ∈ s, z i • (f i).testMat p S.n h = 0) :
    ∑ i ∈ s, z i • ((f i).eval S (k.scuts p)).relax (df i) = 0 :=
  (S.accurate_key hk).sum_eval_eq_zero s f z
    (fun i hi => ((hf i hi).admits (rf i hi)).heard)
    (fun i hi => (hf i hi).fits (WZone.fits_zone _))
    df he

end Single
end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
