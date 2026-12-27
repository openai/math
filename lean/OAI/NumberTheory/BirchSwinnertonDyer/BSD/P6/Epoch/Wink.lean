module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Glimmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Models

/-!
# Flash localization

Using two striped thresholds on an Epoch leaf; this supplies
Gear's flash cuts even for visible motion.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Motion


variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {k : I → Docking} {x : ℝ}

open Time P6.Phase

namespace Roster
variable (X Y : e.Roster hs b k)

abbrev strip (x z : ℝ) : Flavor I := .stripe (X.origin x z)


lemma strip_cost (hx : x ∈ X.leaves) (z) : X.Affordable hx (X.strip x z) where
  bulk := ⟨1,one_pos,fun i => by simpa [strip,Flavor.extra] using (b.rate_pos i).le⟩
  suitable _ _ _ := True.intro

def bar (hx : x ∈ X.leaves) (z : ℝ) : X.y ⟶ X.y :=
  (X.strip_cost hx z).reprise_exists.choose

variable (hx : x ∈ X.leaves)

lemma bar_del (z) : Del 0 (X.bar hx z) := (X.strip_cost hx z).reprise_exists.choose_spec.1

lemma bar_reprise (z) : X.Reprise hx (X.strip x z) (X.bar hx z) :=
  (X.strip_cost hx z).reprise_exists.choose_spec.2

lemma point_bar (z) (i) :
    (PCat.point _ i).map (X.bar hx z) = (X.point i).bar hx z :=
  Reprise.unique ((X.point i).strip_cost hx z)
    ((X.bar_reprise hx z).pull (b.change_point i)) ((X.point i).bar_reprise hx z)


lemma bar_move (M : X.Move Y) (eq : X.root = Y.root) (hy : x ∈ Y.leaves) (z) :
    X.bar hx z ≫ M.raw = M.raw ≫ Y.bar hy z := by
  apply PCat.point_ext
  intro i
  rw [Functor.map_comp,Functor.map_comp,point_bar,point_bar]
  have w : (X.point i).strip x z = (Y.point i).strip x z := by
    unfold strip origin lag
    rw [show (X.point i).root = (Y.point i).root from eq]
  exact Reprise.natural (M.pull (b.change_point i)) eq
    ((X.point i).strip_cost hx z) (w.symm ▸ (Y.point i).strip_cost hy z)
    ((X.point i).bar_reprise hx z) (w.symm ▸ (Y.point i).bar_reprise hy z)

lemma grid_shift (z r u : ℝ) : u ∈ (grid (z-r)).stripe ↔ u+r ∈ (grid z).stripe := by
  simp only [Ticks.mem_stripe,Ticks.bin,grid,sub_sub_eq_add_sub]


lemma bar_id (z) (g : ∀ i t, 0 < (X.a i).wind x () t → t ∈ (grid z).stripe) :
    X.bar hx z = 𝟙 _ := by
  apply PCat.point_ext
  intro i
  rw [point_bar,CategoryTheory.Functor.map_id]
  obtain ⟨_,h⟩ := ((X.point i).strip_cost hx z).price
  apply (((X.point i).bar_reprise hx z).models h).uniq
    ((Models.id (X.point i)).relaxTo h.charge_nonneg)
  unfold note Ready.on
  erw [h.stripe_full,Sat.descend_relax,Sat.descend_id]
  exact fun n _ ht => (grid_shift ..).mpr (g i _ (((X.point i).trial.ray_times hx n _).mp ht))

lemma bar_zero (z) (g : ∀ i t, 0 < (X.a i).wind x () t → t ∉ (grid z).stripe) :
    X.bar hx z = 0 := by
  apply PCat.point_ext
  intro i
  rw [point_bar,Functor.map_zero]
  obtain ⟨w,h⟩ := ((X.point i).strip_cost hx z).price
  apply (((X.point i).bar_reprise hx z).models h).uniq (Models.zero (X.point i) w)
  unfold note Ready.on
  erw [h.stripe_void,Sat.descend_zero]
  exact fun n _ ht hu => g i _ (((X.point i).trial.ray_times hx n _).mp ht) ((grid_shift ..).mp hu)


lemma bar_eq (z z') (g : ∀ i t, 0 < (X.a i).wind x () t →
    (t ∈ (grid z).stripe ↔ t ∈ (grid z').stripe)) :
    X.bar hx z = X.bar hx z' := by
  apply PCat.point_ext
  intro i
  rw [point_bar,point_bar]
  obtain ⟨_,h,k⟩ := (((X.point i).strip_cost hx z).often.and
    ((X.point i).strip_cost hx z').often).exists
  apply (((X.point i).bar_reprise hx z).models h).uniq (((X.point i).bar_reprise hx z').models k)
  unfold note Ready.on
  erw [h.stripe_eq k]
  exact fun n _ ht => (grid_shift ..).trans
    ((g i _ (((X.point i).trial.ray_times hx n _).mp ht)).trans (grid_shift ..).symm)

end Roster

lemma Portrait.inter_bar {R : Ray e.R.W.arch} {h : e.Covers R.G s} (X : e.Portrait R h)
    (hx : x ∈ X.home.leaves) (z) :
    X.pulse.Inter X.pulse (X.home.bar hx z) := by
  apply X.inter_reprise (X.home.bar_reprise hx z) (X.home.strip_cost hx z)
  right
  refine ⟨z,?_⟩
  unfold Roster.strip Roster.origin
  rw [X.home.lag_plate id (fun _ => rfl)]
  simp


variable {A B : Short s}

/-- Grid realizing the nominal threshold on this window. -/
def Shows (A : Short s) (x a z : ℝ) : Prop :=
  ∀ t, 0 < A.val.wind x () t → (t ∈ (grid z).stripe ↔ a ≤ t)

lemma grid_jump (z t : ℝ) (h : z-1 ≤ t) (k : t < z+1) :
    t ∈ (grid (z-1)).stripe ↔ z ≤ t := by
  rw [Ticks.mem_stripe]
  rcases le_or_gt z t with p|p
  · have : (grid (z-1)).bin t = 1 := by
      rw [Ticks.bin_eq,Ticks.atBin,grid]
      simpa using And.intro p k
    simp [this,p]
  have : (grid (z-1)).bin t = 0 := by
    rw [Ticks.bin_eq,Ticks.atBin,grid]
    simpa using And.intro h p
  simp [this,p.not_ge]

lemma shows (hx : A.val.Leaf x) (a) : ∃ z, Shows A x a z := by
  obtain ⟨l,r,w,arc⟩ := A.property.2 x hx
  unfold horizon at w
  let z := max l (min a (l+1/2))
  have lz : l ≤ z := le_max_left ..
  have zr : z ≤ l+1/2 := max_le (by linarith) (min_le_right ..)
  refine ⟨z-1,fun t ht => ?_⟩
  obtain ⟨lt,tr⟩ := arc () t ht
  rw [grid_jump _ _ (by linarith) (by linarith)]
  have : ¬ l+1/2 ≤ t := by linarith
  simp only [z,max_le_iff,min_le_iff,lt,this,true_and,or_false]

def showing (hx : A.val.Leaf x) (a : ℝ) := (shows hx a).choose


lemma shows_showing (hx : A.val.Leaf x) (a) : Shows A x a (showing hx a) :=
  (shows hx a).choose_spec

variable (e hs) (hk : b.Orb k) (q : ℝ → ℝ)

abbrev stillFrame (A : Short s) :=
  Roster.fixed e hs hk (q A.val.root) A

variable (hx : A.val.Leaf x)

/-- Sharp nominal threshold on the leaf. -/
abbrev shutter (a : ℝ) :
    (e.scheme hs hk q).obj A ⟶ (e.scheme hs hk q).obj A :=
  (e.stillFrame hs hk q A).bar (Finset.mem_erase.mpr hx.symm) (showing hx a)

lemma shutter_trim (a) (t : Trim A.val B.val) (hy : B.val.Leaf x) :
    e.shutter hs hk q hx a ≫ (e.scheme hs hk q).map (homOfLE t.le) =
      (e.scheme hs hk q).map (homOfLE t.le) ≫ e.shutter hs hk q hy a := by
  have H : Adm 0 (q A.val.root) (q B.val.root) A B :=
    .same t.le t.root (by rw [t.root])
  rw [e.scheme_hop,e.hop_same hs hk H t.root]
  exact Eq.trans
    ((e.stillFrame hs hk q A).bar_move (e.stillFrame hs hk q B) _
      (Roster.fixedMove e hs hk H) t.root _ _)
    (congrArg (_ ≫ ·) ((e.stillFrame hs hk q B).bar_eq _ _ _ fun _ u hu =>
      (shows_showing hx a u (hu.trans_le (t.wind _ hx _ _))).trans
        (shows_showing hy a u hu).symm))


abbrev wink (a d ε : ℝ) :=
  e.shutter hs hk q hx a - e.shutter hs hk q hx (d+ε)

lemma wink_del (a d ε) : Del 0 (e.wink hs hk q hx a d ε) :=
  ((e.stillFrame hs hk q A).bar_del _ _).sub ((e.stillFrame hs hk q A).bar_del _ _)

lemma pal_wink (a d ε) :
    e.pal hs q A A (e.wink hs Bgt.orb_plasma q hx a d ε) := by
  intro R h
  rw [wink,sub_eq_add_neg]
  exact ((e.focus q A R h).inter_bar _ _).add ((e.focus q A R h).inter_bar _ _).neg

variable {a d ε : ℝ}

lemma wink_trim (t : Trim A.val B.val) (hy : B.val.Leaf x) :
    e.wink hs hk q hx a d ε ≫ (e.scheme hs hk q).map (homOfLE t.le) =
      (e.scheme hs hk q).map (homOfLE t.le) ≫ e.wink hs hk q hy a d ε := by
  simp only [wink, Preadditive.sub_comp, Preadditive.comp_sub,
    e.shutter_trim hs hk q hx _ t hy]

lemma wink_id (pos : 0 < ε)
    (h : ∀ c u, 0 < A.val.wind x c u → u ∈ Set.Icc a d) :
    e.wink hs hk q hx a d ε = 𝟙 _ := by
  have m : e.shutter hs hk q hx a = 𝟙 _ :=
    (e.stillFrame hs hk q A).bar_id _ _ (fun _ u hu =>
      (shows_showing hx a u hu).mpr (h _ _ hu).1)
  have n : e.shutter hs hk q hx (d+ε) = 0 :=
    (e.stillFrame hs hk q A).bar_zero _ _ (fun _ u hu =>
      (shows_showing hx _ u hu).not.mpr ((h _ _ hu).2.trans_lt (by linarith)).not_ge)
  rw [wink,m,n,sub_zero]

lemma wink_zero (ad : a < d) (pos : 0 < ε)
    (h : ∀ c u, 0 < A.val.wind x c u → u ∉ Set.Ioo (a-ε) (d+ε)) :
    e.wink hs hk q hx a d ε = 0 := by
  apply sub_eq_zero.mpr
  refine (e.stillFrame hs hk q A).bar_eq _ _ _ (fun _ u hu =>
    (shows_showing hx a u hu).trans (Iff.trans ?_ (shows_showing hx (d+ε) u hu).symm))
  exact ⟨fun k => le_of_not_gt fun v => h _ _ hu ⟨by linarith,v⟩, fun k => by linarith⟩

lemma wink_trim_spec (ad : a < d) (pos : 0 < ε) (B : Short s) (t : Trim A.val B.val) :
    ∃ g, let r : (e.scheme hs hk q).obj A ⟶ (e.scheme hs hk q).obj B :=
            (e.scheme hs hk q).map (homOfLE t.le)
      e.wink hs hk q hx a d ε ≫ r = r ≫ g ∧
      ((∀ c u, 0 < B.val.wind x c u → u ∈ Set.Icc a d) → g = 𝟙 _) ∧
      ((∀ c u, 0 < B.val.wind x c u → u ∉ Set.Ioo (a-ε) (d+ε)) → g = 0) :=
  ⟨_,e.wink_trim hs hk q hx t ((t.leaf _).mp hx),e.wink_id hs hk q _ pos,
    e.wink_zero hs hk q _ ad pos⟩

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
