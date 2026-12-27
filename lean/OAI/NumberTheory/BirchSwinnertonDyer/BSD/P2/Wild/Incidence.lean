module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Compare

/-!
# Incidence and bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory MonoidalCategory H Realm Tape Rx
open Filter Topology

universe u
variable {A : Arith.{u}}

section
variable {X : A.C} [Bundle X] {a b x y : Realm X} {m c c' : ℝ}

/-- The modification x on the grade b/a; rank m, defect c. -/
structure Mark (b a x : Realm X) (m c : ℝ) : Prop where
  closed : Closed a
  below : a ≤ x
  above : x ≤ b
  rank : wt b - wt a = m
  full : wt x = wt b
  price : valn b - valn x = c

namespace Mark

variable (h : Mark b a x m c)
include h

lemma le : a ≤ b := h.below.trans h.above

lemma nn : 0 ≤ m := h.rank ▸ sub_nonneg.mpr (wt_mono h.le)

lemma band {s : Ray A} (hs : 0 ≤ s) :
    Mark b a (a ⊔ slide s b) m (m * cost s) :=
  ⟨h.closed,le_sup_left,sup_le h.le (slide_le ..),h.rank,wt_band h.le _, by
    rw [slide, h.closed.valn_band h.le, Ray.step_charge hs, h.rank, sub_sub_cancel]⟩

lemma nested (k : Mark b a y m c') (le : y ≤ x) : GLE x y (c'-c) := by
  rw [gle_nested le, h.full,k.full, ← k.price, ← h.price]
  exact ⟨rfl,by linarith⟩

lemma shrink {s t : Ray A} (hs : 0 ≤ s) (ht : s ≤ t) (deep : slide t b ≤ x)
    {ε : ℝ} (hi : cost t ≤ cost s + ε/2) (lo : m * cost s ≤ c + m*(ε/2)) :
    GLE x (a ⊔ slide s b) (m*ε) ∧ GLE (a ⊔ slide s b) x (m*(ε/2)) := by
  have cheap := mul_le_mul_of_nonneg_left hi h.nn
  have left := sup_le h.below deep
  have right := sup_le_sup (le_refl a) (slide_anti b ht)
  have k := h.band (hs.trans ht)
  exact ⟨((h.nested k left).mono le_rfl right).weaken (by linarith),
    (((h.band hs).nested k right).mono le_rfl left).weaken (by linarith)⟩

end Mark
end

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {w : ℝ} {p q d : Profile}
variable {P Q D : Rx}

def L (w : ℝ) (P : Rx) := orig (T.lat w P)
abbrev K (w : ℝ) (p : Profile) := L T w (ofSeam p)

omit [H.Good A] in
lemma K_kernel (w : ℝ) (p : Profile) : K T w p = orig (sat (T.kernel w p)) := by
  rw [K,L,T.lat_ofSeam]

omit [H.Good A] in
@[simp] lemma L_zero (w : ℝ) : L T w 0 = ⊤ := by simp [L]

omit [H.Good A] in
@[simp] lemma K_zero (w : ℝ) : K T w 0 = ⊤ := by simp [K]

omit [H.Good A] in
lemma closed_L (w : ℝ) (hp : P.Reg F) : Closed (L T w P) :=
  closed_orig (T.saturated_lat w hp)

omit [H.Good A] in
lemma closed_K (w : ℝ) (p : Profile) : Closed (K T w p) := by
  rw [K_kernel]; exact closed_orig (saturated_sat _)

lemma L_anti (w : ℝ) (hp : P.Reg F) (hq : Q.Reg F) (le : P ≤ Q) :
    L T w Q ≤ L T w P := orig_mono (T.lat_antitone w hp.mixed hq.mixed le)

lemma K_anti (w : ℝ) (hp : p.Regular F) (hq : q.Regular F) (le : p ≤ q) :
    K T w q ≤ K T w p :=
  L_anti T w (.ofSeam hp) (.ofSeam hq) (by simpa using le)

lemma L_drop (w : ℝ) (hp : P.Reg F) (hq : Q.Reg F) :
    L T w (P+Q) ≤ L T w P :=
  L_anti T w hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)

lemma K_drop (hp : p.Regular F) (hq : q.Regular F) : K T w (p+q) ≤ K T w p :=
  K_anti T w hp (hp.add hq) (le_add_of_nonneg_right hq.nonneg)

section
variable [T.Detection]

lemma wt_L (hp : P.Reg F) (hw : P.mu ≤ w) : wt (L T w P) = w - P.mu := by
  rw [L, wt_orig, vol, ← size_liftCut, T.liftCut_lat w hp.mixed,
    T.size_latCut_of_le hp.mixed hw]

lemma wt_K (hp : p.Regular F) (hw : p.mu ≤ w) : wt (K T w p) = w - p.mu := by
  rw [K, wt_L T (.ofSeam hp) (by rwa [mu_ofSeam]), mu_ofSeam]

lemma wt_slot (hd : D.Reg F) (hp : P.Reg F) (hw : (D+P).mu ≤ w) :
    wt (L T w D) - wt (L T w (D+P)) = P.mu := by
  rw [wt_L T (hd.add hp) hw, wt_L T hd
    ((mu_mono (le_add_of_nonneg_right hp.nonneg)).trans hw), mu_add]
  ring

lemma wt_drop (hd : d.Regular F) (hp : p.Regular F) (hw : (d+p).mu ≤ w) :
    wt (K T w d) - wt (K T w (d+p)) = p.mu := by
  rw [K, K, ofSeam_add, wt_slot T (.ofSeam hd) (.ofSeam hp)
    (by rwa [← ofSeam_add, mu_ofSeam]), mu_ofSeam]

lemma codim_K (hp : p.Regular F) (hw : p.mu ≤ w) :
    wt (⊤ : Realm (T.obj w)) - wt (K T w p) = p.mu := by
  simpa using wt_drop T (w := w) .zero hp (by rwa [zero_add])

lemma mark (h : Square F w D P Q) :
    Mark (L T w D) (L T w (D+P)) (orig (T.sumKernel w D P Q)) P.mu (P.contact Q) := by
  obtain ⟨e,d⟩ := T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide
  refine ⟨closed_L T w (h.prior.add h.left), orig_mono le_sup_left, orig_mono (h.sum_le T),
    wt_slot T h.prior h.left h.wide_left.le, ?_, ?_⟩
  · simp only [L, wt_orig, vol, ← size_liftCut, sumKernel, e, T.liftCut_lat w h.prior.mixed]
  · rw [L, valn_orig, valn_orig]; exact d

end

/-- Coverage of a seam contact after any seam prior. -/
def Hit (F : Level) (p q : Profile) (s : Stride A) : Prop :=
  ∀ ⦃w d⦄, Profile.Regular F d → (d+p+q).mu < w →
    act s (K T w d) ≤ K T w (d+p) ⊔ K T w (d+q)

abbrev Cover (F : Level) (p q : Profile) (s : Ray A) := Hit T F p q s.step

variable {T}

omit [H.Good A] in
lemma Hit.wide {s : Stride A} (h : Hit T F p q s) (hw : (p+q).mu < w) :
    act s ⊤ ≤ K T w p ⊔ K T w q := by
  simpa using h (w := w) .zero (by rwa [zero_add])

lemma Hit.add {q' : Profile} {s t : Stride A} (h : Hit T F p q s)
    (h' : Hit T F p q' t) (hp : p.Regular F) (hq : q.Regular F) (hq' : q'.Regular F) :
    Hit T F p (q+q') (s+t) := by
  intro w d hd hw
  rw [add_act, ← add_assoc d q]
  rw [← add_assoc] at hw
  have hw₁ : (d+p+q).mu < w :=
    (Profile.mu_mono (le_add_of_nonneg_right hq'.nonneg)).trans_lt hw
  refine (act_mono t (h hd hw₁)).trans ?_
  rw [act_sup]
  refine sup_le ((act_le ..).trans le_sup_left) ?_
  rw [add_right_comm d] at hw
  refine (h' (hd.add hq) hw).trans (sup_le_sup ?_ le_rfl)
  rw [add_right_comm]
  exact K_drop T (hd.add hp) hq

namespace Cover

variable {s t : Ray A}


omit [H.Good A] in
lemma after (h : Cover T F p q s) (hd : d.Regular F) (hw : (d+p+q).mu < w) :
    slide s (K T w d) ≤ K T w (d+p) ⊔ K T w (d+q) :=
  h hd hw

omit [H.Good A] in
lemma lim {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Ray A} (hf : Tendsto f l (𝓝 s))
    (h : ∀ᶠ i in l, Cover T F p q (f i)) : Cover T F p q s :=
  fun _ _ hd hw => slide_le_of_lim hf (h.mono fun _ hi => hi.after hd hw)

lemma detect [T.Detection] (h : Cover T F p q s) (hp : p.Regular F)
    (pos : 0 < p.mu) (nn : 0 ≤ s)
    (lower : ∀ w, K T w q ≤ K T w p ⊔ slide t ⊤) : t ≤ s := by
  obtain ⟨w,hw⟩ := exists_gt (max p.mu (p+q).mu)
  obtain ⟨u,v⟩ := max_lt_iff.mp hw
  have g := sub_pos.mp ((codim_K T hp u.le).symm ▸ pos)
  rw [← (closed_K T w p).slide_le_band le_top g nn]
  exact (h.wide v).trans (sup_le le_sup_left (lower w))

end Cover

structure View (F : Level) (w : ℝ) (p q : Profile) : Prop where
  left : p.Regular F
  right : q.Regular F
  sep : p ⊓ q = 0
  wide : (p+q).mu < w
  pos : 0 < p.mu

lemma seam_contact (p q : Profile) : (ofSeam p).contact (ofSeam q) = p.contact q := by
  simp [contact, Profile.contact, mul_comm]

lemma seam_square (hd : d.Regular F) (hp : p.Regular F) (hq : q.Regular F)
    (sep : p ⊓ q = 0) (wide : (d+p+q).mu < w) :
    Square F w (ofSeam d) (ofSeam p) (ofSeam q) :=
  ⟨.ofSeam hd,.ofSeam hp,.ofSeam hq,by rw [←ofSeam_inf, sep, ofSeam_zero],
    by rwa [←ofSeam_add,←ofSeam_add,mu_ofSeam]⟩

variable (T) [T.Detection]

omit [H.Good A] [T.Good] [T.Detection] in
lemma seam_sum (w : ℝ) (d p q : Profile) :
    orig (T.sumKernel w (ofSeam d) (ofSeam p) (ofSeam q)) =
      K T w (d+p) ⊔ K T w (d+q) := by
  simp only [sumKernel, orig_sup, K, L, ofSeam_add]

lemma seam_mark (hd : d.Regular F) (hp : p.Regular F) (hq : q.Regular F)
    (sep : p ⊓ q = 0) (wide : (d+p+q).mu < w) :
    Mark (K T w d) (K T w (d+p)) (K T w (d+p) ⊔ K T w (d+q)) p.mu (p.contact q) := by
  have h := mark T (seam_square hd hp hq sep wide)
  rw [seam_sum, ←ofSeam_add, mu_ofSeam, seam_contact] at h
  exact h

namespace View

variable (h : View F w p q)
include h

lemma codim : mass (T.obj w) - vol (T.lat w (ofSeam p)) = p.mu := by
  have wp := (Profile.mu_mono (le_add_of_nonneg_right h.right.nonneg)).trans h.wide.le
  simpa [K,L] using codim_K T h.left wp

lemma full :
    liftCut (T.lat w (ofSeam p) ⊔ T.lat w (ofSeam q)) = ⊤ ∧
    deg (T.obj w) - subdeg (T.lat w (ofSeam p) ⊔ T.lat w (ofSeam q)) = p.contact q := by
  have s := seam_square (w := w) .zero h.left h.right h.sep (by rw [zero_add]; exact h.wide)
  simpa only [ofSeam_zero, zero_add, T.latCut_zero, T.lat_zero, subdeg_top, seam_contact] using
    T.lat_contact s.prior.mixed s.left.mixed s.right.mixed s.apart s.wide

def reader : Reader A where
  B := T.obj w
  bundled := inferInstance
  p := T.lat w (ofSeam p)
  q := T.lat w (ofSeam q)
  sat := T.saturated_lat w (.ofSeam h.left)
  full := (h.full T).1
  pos := sub_pos.mp ((h.codim T).symm ▸ h.pos)

lemma price : (h.reader T).price = p.contact q / p.mu :=
  congrArg₂ (· / ·) (h.full T).2 (h.codim T)

variable {a b : Profile} {v : ℝ}

lemma deep (ha : a.Regular F) (hb : b.Regular F)
    (hd : d.Regular F) (hw : (d+a+b).mu < v) (g : Into F a b p q) :
    (h.reader T).Deep (T.lat v (ofSeam d)) (T.lat v (ofSeam (d+a))) (T.lat v (ofSeam (d+b))) := by
  obtain ⟨_,reg,pair,cmp⟩ := g
  simpa only [Reader.Deep,reader,T.lat_ofSeam] using!
    T.wild_comparison w hd ha hb reg h.left h.right hw pair cmp

lemma shallow (ha : a.Regular F) (hb : b.Regular F) (v : ℝ) (g : Into F p q a b) :
    (h.reader T).Shallow (T.lat v (ofSeam a)) (T.lat v (ofSeam b)) := by
  obtain ⟨_,reg,pair,cmp⟩ := g
  have hc := T.wild_comparison (w := w) v .zero h.left h.right reg ha hb
    (by rw [zero_add]; exact h.wide) pair cmp
  simp only [zero_add, ← T.lat_ofSeam, ofSeam_zero, T.lat_zero] at hc
  exact hc

lemma split (k : View F v a b) (g : Into F a b p q) :
    (h.reader T).Deep ⊤ (k.reader T).p (k.reader T).q :=
  k.shallow T h.left h.right w g

end View

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
