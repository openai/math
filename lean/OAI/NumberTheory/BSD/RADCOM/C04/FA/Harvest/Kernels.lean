module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-!
# Step, box and cone kernels
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard

open Filter Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve}
variable (o : Orchard V P E)
variable {X Y Z : Width} {e f : TI} {v : QRow ℕ}

/-! ## The step cut at Y represents the image of an arrow ending there -/

def stepBits (Y : Width) (e : TI) : o.Bits Y :=
  fun i j => (o.D i).stem (i.idx Y j + e)

def image (Y : Width) (e : TI) := o.kernel Y (o.stepBits Y e)

lemma shows_image (hy : Allowed Y) (he : AllowedStep P e) :
    o.Shows Y (o.stepBits Y e) (o.image Y e) := by
  apply o.shows_kernel hy 0
  filter_upwards [o.indexed hy, o.index he] with i hi hi' j
  have h := (hi j).index.add hi'
  refine ⟨o.stem_mono (hi j).index h (le_add_of_nonneg_right he.nonneg), ?_⟩
  have hc : (o.field Y i j).cost (o.stepBits Y e i j) = 0 := (o.ripe i).stem_cost h
  simp [Arena.AtMost, hc]

lemma len_image (hy : Allowed Y) (he : AllowedStep P e) :
    len (o.image Y e) = massAt (Y - TI.wt e) := by
  have hc : (o.gen Y).codim (o.image Y e) = massAt Y - massAt (Y - TI.wt e) := by
    apply (o.shows_image hy he).codim hy
    filter_upwards [o.indexed hy, o.index he] with i hi hi' j
    have h := (hi j).add hi'
    rw [mul_sub, ← (hi j).mass, ← h.mass,
        ← (o.ripe i).stem_len (hi j).index, ← (o.ripe i).stem_len h.index, sub_sub_sub_cancel_left]
    rfl
  rwa [Ob.codim, o.gen_rank hy, sub_right_inj] at hc

lemma image_sup (hy : Allowed Y) (he : AllowedStep P e) (hf : AllowedStep P f) :
    o.image Y (e ⊔ f) = o.image Y e ⊓ o.image Y f := by
  apply (o.shows_image hy (he.sup hf)).eq ((o.shows_image hy he).inf (o.shows_image hy hf))
  filter_upwards [o.indexed hy, o.index he, o.index hf] with i hi h₁ h₂ j
  rw [stepBits, add_sup]
  exact (o.ripe i).stem_sup ((hi j).index.add h₁) ((hi j).index.add h₂)

lemma gen_im (h : Edge P X Y e) :
    (V.η.arr (o.arr X Y e)).im = o.image Y e := by
  have hs : (V.η.arr (o.arr X Y e)).src = o.gen X := by
    rw [Map.src_arr, (o.on h).src]
  have hl : (V.η.arr (o.arr X Y e)).im ≤ o.image Y e := by
    rw [← Arr.map_full hs]
    apply (o.shows_base h.src).map_le (o.shows_image h.tgt h.step) h
    filter_upwards [o.pace.covers h] with i hi j
    rw [stepBits, shift, hi.idx_shift]
    exact le_rfl
  by_contra hn
  have := strictMono_len (hl.lt_of_ne hn)
  rw [o.len_image h.tgt h.step, ← eq_sub_of_add_eq h.add_wt, Arr.len_im,
    (o.gen_mono h).len_eq, hs, o.gen_rank h.src] at this
  exact this.false

lemma red_im (h : Edge P X Y e) (v : V.Place) {z} (hz : 0 ≤ z) :
    (v.redArr z (o.arr X Y e)).im = v.spec z (o.obj Y) (o.image Y e) := by
  have sat := (o.neutral h.src).saturated_im (o.neutral h.tgt) (o.on h)
  rw [v.im_redArr z (o.on h).tgt, (o.shows_image h.tgt h.step).reg.spec_eq_reduce v hz,
    sat.sat_eq (by rw [← o.gen_im h, V.η.cut_im (by wt) (by wt)])]


/-! ## Root and cone cuts -/

def root (X : Width) (i : Plan) (j : i.Slots X) := (o.D i).root (i.idx X j)

def shoot (X : Width) (i : Plan) (j : i.Slots X) := (o.D i).shoot (i.idx X j)

def rootBits (X : Width) (B : Box) : o.Bits X :=
  fun i j => (o.root X i j).bare B

def coneBits (X : Width) (v : QRow ℕ) (Q : E.Point KB) (β : ℝ) (B : Box) : o.Bits X :=
  fun i j => (o.shoot X i j v).cone Q β B

def bare (X : Width) (B : Box) := o.kernel X (o.rootBits X B)

def cone (X : Width) (v) (Q) (β) (B) := o.kernel X (o.coneBits X v Q β B)

lemma root_ripe (hx : Live X) :
    ∀ᶠ i : Plan in o.U, ∀ j, RipeRoot o.T (o.field X i j) (o.root X i j) := by
  filter_upwards [o.indexed hx.allowed] with i hi j
  rw [o.field_eq (hi j)]
  exact ((o.ripe i).here ((hi j).live hx)).root

lemma shoot_ripe (hx : Live X) (hv : v.Primitive) :
    ∀ᶠ i : Plan in o.U, ∀ j,
      RipeShoot o.T (o.field X i j) (extent X.1 v) (o.root X i j) (o.shoot X i j v) := by
  filter_upwards [o.indexed hx.allowed, o.probe hv] with i hi h j
  rw [o.field_eq (hi j), ← (hi j).span hx h]
  exact ((o.ripe i).here ((hi j).live hx)).shoot h

variable {A B : Box} {Q : E.Point KB} {β : ℝ} {p : Nat.Primes} {F : NF}

lemma shoot_local (hx : Live X) (hv : v.Primitive) (hp : p ∈ P) (s : Sector F (some p)) :
    ∀ᶠ i : Plan in o.U, ∀ j,
      UnaryLocal (o.field X i j) (extent X.1 v) (o.root X i j) (o.shoot X i j v) s :=
  (o.shoot_ripe hx hv).mono fun _ hi j => (hi j).loc s (o.good hp)

lemma shows_bare (hx : Live X) (hb : B.mass ≤ X.2) :
    o.Shows X (o.rootBits X B) (o.bare X B) := by
  apply o.shows_kernel hx.allowed (density X.1 * B.mass * boxRate o.T.C 0 B X.2)
  filter_upwards [o.root_ripe hx] with i hi j
  refine ⟨(hi j).le hb, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  have h := (hi j).cost hb
  rw [(hi j).length hb] at h
  exact h

lemma codim_bare (hx : Live X) (hb : B.mass ≤ X.2) :
    (o.gen X).codim (o.bare X B) = density X.1 * B.mass := by
  apply (o.shows_bare hx hb).codim hx.allowed
  filter_upwards [o.root_ripe hx] with i hi j
  rw [← mul_assoc]
  exact (hi j).length hb

lemma cost_bare (hx : Live X) (hb : B.mass ≤ X.2) :
    V.qdeg (o.obj X) (o.bare X B) ≤ density X.1 * B.mass * boxRate o.T.C 0 B X.2 := by
  rw [← o.codim_bare hx hb]
  exact (o.shows_bare hx hb).charge ((o.root_ripe hx).mono fun _ hi j => (hi j).cost hb)


lemma bare_anti (hx : Live X) (hb : B.mass ≤ X.2) (hle : A ≤ B) :
    o.bare X B ≤ o.bare X A := by
  apply (o.shows_bare hx hb).le (o.shows_bare hx ((Box.mass_le_mass hle).trans hb))
  filter_upwards [o.root_ripe hx] with i hi j
  exact (hi j).mono hb hle

lemma bare_map (h : Edge P X Y e) (hx : Live X) (hb : B.mass ≤ X.2) :
    (V.η.arr (o.arr X Y e)).map (o.bare X B) ≤ o.bare Y B := by
  apply (o.shows_bare hx hb).map_le (o.shows_bare (h.live hx) (hb.trans h.le.2)) h
  filter_upwards [o.indexed h.src, o.indexed h.tgt, o.idx_le h] with i hi hi' hl j
  exact (o.ripe i).bare_le ((hi' _).live (h.live hx)) ((hi j).live hx) (hl j)
    (by rw [(hi j).w]; exact hb)

lemma shows_cone (hx : Live X) (hv : v.Primitive) (hq : Q ∈ E.labels)
    (hp : 0 < β) (hb : B.mass ≤ X.2) :
    o.Shows X (o.coneBits X v Q β B) (o.cone X v Q β B) := by
  obtain ⟨k, hk⟩ := E.mem_labels.mp hq
  apply o.shows_kernel hx.allowed (density X.1 * o.T.coneRate k B X.2 (extent X.1 v) Q β)
  filter_upwards [o.shoot_ripe hx hv] with i hi j
  rw [← mul_assoc]
  exact ⟨((hi j).cone hq).le hb hp, (hi j).cost k hb hk hp⟩

lemma cone_map (h : Edge P X Y e) (hx : Live X) (hv : v.Primitive) (hq : Q ∈ E.labels)
    (hp : 0 < β) (hb : B.mass ≤ X.2) :
    (V.η.arr (o.arr X Y e)).map (o.cone X v Q β B) ≤ o.cone Y v Q β B := by
  apply (o.shows_cone hx hv hq hp hb).map_le
    (o.shows_cone (h.live hx) hv hq hp (hb.trans h.le.2)) h
  filter_upwards [o.indexed h.src, o.indexed h.tgt, o.idx_le h, o.probe hv] with i hi hi' hl hv j
  exact (o.ripe i).cone_le ((hi' _).live (h.live hx)) ((hi j).live hx) (hl j)
    (by rw [(hi j).w]; exact hb) hv hq hp
/-! ## Incidence -/

lemma cover {S} (h : Edge P X Y e) (h' : Edge P Y Z f)
    (k' : Edge P S Z e) (hsup : e ⊔ f = e + f)
    (hm : massAt Z + massAt X = massAt Y + massAt S) :
    (V.η.arr (o.arr Y Z f)).im ⊔ (V.η.arr (o.arr S Z e)).im = (o.gen Z).full := by
  have hz := h'.tgt
  rw [o.gen_im h', o.gen_im k', sup_comm]
  have hl := sup_le (o.shows_image hz h.step).reg.le (o.shows_image hz h'.step).reg.le
  by_contra hn
  have hc := strictMono_len (hl.lt_of_ne hn)
  rw [Ob.len_full, o.gen_rank hz] at hc
  have hv := len_val (o.image Z e) (o.image Z f)
  rw [← o.image_sup hz h.step h'.step, hsup, o.len_image hz (h.step.add h'.step),
    o.len_image hz h.step, o.len_image hz h'.step, ← eq_sub_of_add_eq (h.add h').add_wt,
    ← eq_sub_of_add_eq k'.add_wt, ← eq_sub_of_add_eq h'.add_wt] at hv
  linarith

private lemma sup_singles {α : Type} {a b : α} (h : a ≠ b) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Finsupp.single a t ⊔ Finsupp.single b u = Finsupp.single a t + Finsupp.single b u := by
  classical
  ext c
  simp only [Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · exact (h (h₁.trans h₂.symm)).elim
  all_goals simp [ht, hu]


variable {t u : ℝ}

lemma sup_digit {q} (h : p ≠ q) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    TI.digit p t ⊔ TI.digit q u = TI.digit p t + TI.digit q u :=
  Prod.ext (by simp) (sup_singles h ht hu)

lemma sup_wall {k l} (h : k ≠ l) (ht : 0 ≤ t) (hu : 0 ≤ u) (v v') :
    TI.wall' v k t ⊔ TI.wall' v' l u = TI.wall' v k t + TI.wall' v' l u := by
  rw [TI.wall'_apply, TI.wall'_apply]
  refine Prod.ext ?_ (by simp)
  exact sup_singles (fun e => h (Prod.mk.inj e).2) (mul_nonneg ht (sq_nonneg _))
    (mul_nonneg hu (sq_nonneg _))

open QMat in
lemma triangle (hx : Live X) {m n : ℕ} (hne : m ≠ n)
    (ha : X.1 = (3 : ℝ) • HMat.diagId {m,n}) (k : ℤ)
    (hr : RatReal t) (ht : 0 < t) (hu : t < 1) :
    o.image X (TI.wall' (unitRow m + unitRow n) 0 1) ≤
      o.image X (TI.wall' (unitRow m) k t) ⊔ o.image X (TI.wall' (unitRow n) (-k) (1-t)) := by
  have hk {v : QRow ℕ} {k s} (hv : v.Normed) (hr : RatReal s) (hs : 0 ≤ s) :=
    o.shows_image hx.allowed (AllowedStep.wall hv.rat hv.ne k hr hs)

  have h₁ := normed_unitRow m
  have h₂ := normed_unitRow n
  have h₃ := normed_unitRow_add hne
  apply (hk h₃ RatReal.one zero_le_one).le ((hk h₁ hr ht.le).sup
    (hk h₂ (RatReal.one.sub hr) (sub_nonneg.mpr hu.le)))
  rw [TI.wall'_eq h₁, TI.wall'_eq h₂, TI.wall'_eq h₃]
  filter_upwards [o.indexed hx.allowed, o.pace.axes {m,n}] with i hi ha' j
  exact ((o.ripe i).here ((hi j).live hx)).triangle k (ha' (by simp)) (ha' (by simp)) hne
    (by rw [(hi j).A, ha]) hr ht hu

lemma clear (hx : Live X) (hv : v.Primitive) (hr : RatReal t) (ht : 0 < t)
    (hp : p ∈ P) (hq : Q ∈ E.labels) (hβ : 0 < β)
    (hb : B.mass ≤ X.2) (ha : B.h * logPrime p ≤ X.2)
    (hlt : t + B.h/β < extent X.1 v) {z} (hz : 0 < z) :
    (V.place p).spec z (o.obj X) (o.cone X v Q β B) ⊔
        (V.place p).spec z (o.obj X) (o.image X (TI.wall' v 0 t)) =
      ((V.place p).red z (o.obj X)).full := by
  obtain ⟨s⟩ : Nonempty (Sector ⊥ (some p)) := inferInstance
  apply (o.shows_cone hx hv hq hβ hb).apart
    (o.shows_image hx.allowed (.wall hv.rat hv.ne 0 hr ht.le)) s hz
  filter_upwards [o.indexed hx.allowed, o.probe hv] with i hi h j

  rw [o.field_eq (hi j)]
  exact ((o.ripe i).here ((hi j).live hx)).local_wall s h (o.good hp)
    (by rw [(hi j).w]; exact ha) hq hβ hr ht (by rwa [(hi j).span hx h])

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Orchard
