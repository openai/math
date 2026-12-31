module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fly

/-!
# Ink-friendly expression rules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Scale Filter CX Fabric Point.Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {S : Stage K} {p : ℕ} [Fact p.Prime]
    (T : Zoom S.E) {D : Finset (Place ℚ)}
variable {J : Type} {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
variable {x y : ℕ} {E : HS I K} {e : RowSeq I (Seam K)}
    {r : HD I K} {r' : RowSeq I (Paint K)}

section

variable {R : Type} [Ring R] {F : Fabric R (Paint K)}
variable {a b : Set (Paint K)} {d d' : Paint K}

open Classical in
def crop (b : Set (Paint K)) (f : F.Op F a d) : F.Op F b d :=
  if h : F.Covers a b then f.restrict h else 0

lemma crop_at (h : F.Covers a b) (f : F.Op F a d) :
    crop b f = f.restrict h := by rw [crop, dite_eq_left h]

open Classical in
def raiseAt (d' : Paint K) (f : F.Op F a d) : F.Op F a d' :=
  if h : d ≤ d' then f.pay h else 0

lemma raise_at (h : d ≤ d') (f : F.Op F a d) :
    raiseAt d' f = f.pay h := by rw [raiseAt, dite_eq_left h]
end

abbrev Big (p : ℕ) [Fact p.Prime] (c : Set (HD I K)) (r : HD I K) :=
  (Hull T I p).Op (Hull T I p) c r

abbrev SmallOps (S : Stage K) (p : ℕ) [Fact p.Prime]
    (c : RowSeq I (Set (Paint K))) (r : RowSeq I (Paint K)) :=
  ∀ n i, (pairCell S p n).Op (pairCell S p n) (c n i) (r n i)

variable {c b : Set (HD I K)} {c' b' : RowSeq I (Set (Paint K))}

/-- InksOp for the fleet in question, keeping representatives explicit and
allowing composition, restriction and payment. We detect hyper equations by
testing eventually on rows (possibly junk exceptionally, via crop, raiseAt). -/
def Etch (hc : Cart c c') (hr : Draw r r')
    (f : Big T p c r) (f' : SmallOps S p c' r') : Prop :=
  T.InksOp (vaults S p I) (vaults S p I) hc hr f f'

lemma edge (ρ : AbsGal ℚ → Matrix J J ℤ_[p]) (x y : ℕ) (hE : 0 ≤ E)
    (he : Draw E e) (hr : Draw r r') (j k) :
    Etch T (cart_edge x y hE he) hr ((fly T ρ).move x y E r j k)
      (fun n i => brush S ρ n x y (e n i) (r' n i) j k) :=
  fly_inks T ρ x y hE he hr j k

namespace Etch

lemma zero (p : ℕ) [Fact p.Prime] (hc : Cart c c') (hr : Draw r r') :
    Etch (p:=p) T hc hr 0 (fun _ _ => 0) :=
  InksOp.zero

lemma id (p : ℕ) [Fact p.Prime] (hc : Cart c c') :
    Etch (p:=p) T hc draw_zero (Op.id _ _) (fun _ _ => Op.id _ _) :=
  InksOp.id

lemma mid (p : ℕ) [Fact p.Prime] (hc : Cart c c') [DecidableEq J] (j k : J) :
    Etch (p:=p) T hc draw_zero (Op.mid _ _ _ j k)
      (fun _ _ => if j = k then Op.id _ _ else 0) := by
  by_cases h : j = k
  · simpa only [Op.mid_apply, ite_eq_left h] using (id T p hc)
  · simpa only [Op.mid_apply, ite_eq_right h] using (zero T p hc draw_zero)

variable {T} {s : HD I K} {s' : RowSeq I (Paint K)}
    {hc : Cart c c'} {hr : Draw r r'} {hs : Draw s s'}
    {f : Big T p c r} {g : Big T p c s}
    {f' : SmallOps S p c' r'} {g' : SmallOps S p c' s'}

lemma comp (hg : Etch T hc hs g g') (hf : Etch T hc hr f f') :
    Etch T hc (hr.add hs) (g.comp f) (fun n i => (g' n i).comp (f' n i)) :=
  InksOp.comp hg hf

lemma sum [Fintype J] {f : J → Big T p c r} {f' : J → SmallOps S p c' r'}
    (h : ∀ j, Etch T hc hr (f j) (f' j)) :
    Etch T hc hr (∑ j, f j) (fun n i => ∑ j, f' j n i) := by
  rw [show (fun n i => ∑ j, f' j n i) = ∑ j, f' j from
    funext fun n => funext fun i => by simp]
  exact InksOp.sum _ (fun j _ => h j)

lemma pay (hf : Etch T hc hr f f') (hs : Draw s s') (h : r ≤ s) :
    Etch T hc hs (f.pay h) (fun n i => raiseAt (s' n i) (f' n i)) := by
  refine InksOp.pay hf hs h ?_
  filter_upwards [(hr.le hs).mp h] with n hn i
  exact ⟨hn i, raise_at ..⟩

lemma cut (hf : Etch T hc hr f f') (hb : Cart b b') (h : (Hull T I p).Covers c b)
    (h' : ∀ᶠ n in uf.f, ∀ i, (pairCell S p n).Covers (c' n i) (b' n i)) :
    Etch T hb hr (f.restrict h) (fun n i => crop (b' n i) (f' n i)) := by
  refine InksOp.restrict hf hb h ?_
  filter_upwards [h'] with n hn i
  exact ⟨hn i, crop_at ..⟩

lemma eq (hf : Etch T hc hr f f') {g g'} (hg : Etch (p:=p) T hc hr g g')
    (e : ∀ᶠ n in uf.f, ∀ i, f' n i = g' n i) :
    f = g :=
  InksOp.eq (InksOp.of_ae hf e) hg

lemma eq_pay (hf : Etch T hc hr f f') (hg : Etch T hc hs g g') (h : s ≤ r)
    (e : ∀ᶠ n in uf.f, ∀ i (h : s' n i ≤ r' n i), f' n i = (g' n i).pay h) :
    f = g.pay h := by
  apply hf.eq (hg.pay hr h)
  filter_upwards [e, (hs.le hr).mp h] with n hn h i
  rw [hn i (h i), raise_at (h i)]

lemma pay_eq (hf : Etch T hc hr f f') (hg : Etch T hc hs g g')
    {u : HD I K} (h : r ≤ u) (k : s ≤ u)
    (e : ∀ᶠ n in uf.f, ∀ i (h : r' n i ≤ reps u n i) (k : s' n i ≤ reps u n i),
      (f' n i).pay h = (g' n i).pay k) :
    f.pay h = g.pay k := by
  apply (hf.pay (draw u) h).eq_pay hg k
  filter_upwards [e, (hr.le (draw u)).mp h] with n hn h i k
  rw [raise_at (h i)]
  exact hn i (h i) k

/-- Cut with covers on every row (no conditional). -/
lemma cleave {c b : Set (HD I K)} {c' b' : RowSeq I (Set (Paint K))}
    {hc : Cart c c'} {hr : Draw r r'} {f : Big T p c r} {f' : SmallOps S p c' r'}
    (hf : Etch T hc hr f f') (hb : Cart b b') (h : (Hull T I p).Covers c b)
    (h' : ∀ n i, (pairCell S p n).Covers (c' n i) (b' n i)) :
    Etch T hb hr (f.restrict h) (fun n i => (f' n i).restrict (h' n i)) :=
  InksOp.restrict hf hb h (.of_forall fun n i => ⟨h' n i,rfl⟩)
