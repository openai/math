module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mouth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Recoil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Repeat
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Flatiron

/-!
# The recurrence calculation on fibers

Before and after projection. Given compatible layout (Riff),
we deduce that regen applied to chip residues lands in Γ.
The final section also covers gliding the feedback past movement.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll

open Studio Fabric.Op

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {J : Type} [Fintype J] [DecidableEq J] {m : Roll F J}

lemma Glides.padded {can : Admit I K} (h : m.Glides can)
    {x y : ℕ} {E : HS I K} {r : HD I K}
    (he : 0 ≤ E) (h1 : can x y E r) (h2 : can x y (E+E) r) (i j) :
    (m.move x y E r i j).Padded := by
  have le : E ≤ E+E := le_add_of_nonneg_right he
  have eq := h.smaller h2 h1 le (cover_smaller F x y le he) le_rfl le_rfl
  have entry : ((m.move x y (E+E) r i j).restrict (cover_smaller F x y le he)) =
      m.move x y E r i j := Matrix.ext_iff.mpr eq i j
  exact .mk (map_add ..) entry

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Scale Studio Studio.Fabric CX

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {D ι : Type}
variable {E : Point} {U P X : Hull E I K}

abbrev petit (S : Finset (Place ℚ)) (x : ℕ) : HD I K :=
  mark x (HP.stamp S HB.cubeFee)

abbrev chip (x : ℕ) (q : RowSeq I Nat.Primes) (h : HB I) : HD I K :=
  mark x (HP.tagPrime q h)

structure Riff (w : Wind ι) (S : Finset (Place ℚ)) (x y : ℕ)
    (q : RowSeq I Nat.Primes) (h : HB I) (C : Fin (w.n+1) → HS I K) :
    Prop where
  envoy (i) : Envoy S x y (C i) (tax S x)
  small (i : Fin w.n) : Envoy S x y (C i.succ) (petit S x)
  double (i : Fin w.n) : Envoy S x y (C i.succ + C i.succ) (petit S x)
  le : (petit S x : HD I K) ≤ tax S x
  tick : Tick S q
  notch : ∃ c, ∀ i, Notch (C i) c q (fun _ _ => i.val)
  nonneg : 0 ≤ h
  den : Batch.QEntries (Roll.denomRow w q)
  coef (i) : Batch.QEntries (Roll.coefRow w q i)

lemma tether_single {v : U.F.Op P.F ∅ 0} (st : ∀ g, v.Stirs U.spin P.spin g)
    (z hz) :
    Tether v (U.spin.single z hz) (P.spin.single z hz) := by
  intro J d i x
  rw [show (U.spin.single z hz).every J d = _ from (U.spin.act_single z hz J d).symm,
    show (P.spin.single z hz).every J d = _ from (P.spin.act_single z hz J d).symm]
  exact (((st (I.diag z hz)).cut _).H _ (.diag ..) (.diag ..) i x).symm

abbrev coev (P : Hull E I K) (m : Roll P.F (D × ι)) (x y : ℕ)
    (r : HD I K) (B : HS I K) := Rotor.gCount (m.move x y B r)

variable {w : Wind ι} {S : Finset (Place ℚ)} {x y : ℕ}
variable {q : RowSeq I Nat.Primes} {h : HB I} {C : Fin (w.n+1) → HS I K}
variable {J : Set (HD I K)}

namespace Riff
variable (R : Riff w S x y q h C)

abbrev Pulse (_ : Riff w S x y q h C) (P : Hull E I K) (J) :=
  Passage P.F J (chip x q h) (seam x y (C 0)) (fun i : Fin w.n => seam x y (C i.succ))

abbrev z (R : Riff w S x y q h C) (P : Hull E I K) := P.spin.single _ R.den

abbrev u (R : Riff w S x y q h C) (P : Hull E I K) (i) := P.spin.single _ (R.coef i)

variable [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable {m : Roll P.F (D × ι)}

lemma refills (pass : R.Pulse P J)
    (g : m.Glides (Envoy S)) (t : m.Turns S P.spin w) (j l) :
    Refills pass R.le (R.z P) (R.u P)
      (coev P m x y (tax S x) (C 0) j l)
      (fun i => coev P m x y (petit S x) (C i.succ) j l) := by
  obtain ⟨c,hc⟩ := R.notch
  let L := insert (seam x y (C 0)) (insert (chip x q h) J)
  have pin : P.F.Covers {chip x q h} L :=
    P.F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert ..)))
  have ce (i) : P.F.Covers {seam x y (C i)} L := by
    cases i using Fin.cases with
    | zero => exact P.F.covers_subset (Op.layer ..)
    | succ i => exact (pass.divide i).coversL

  have law := t.recurAt R.envoy R.tick hc R.nonneg pin ce j.1 (j.2,l) R.den R.coef
  refine law.trans (Finset.sum_congr rfl fun i _ => ?_)
  have e := g.levelAt (R.envoy i.succ) (R.small i) (ce i.succ) le_rfl R.le
  simp only [Op.mpay_refl] at e
  rw [e]
  rfl

abbrev Source (_ : Riff w S x y q h C) (U : Hull E I K) (J t) :=
  ι → U.co (insert (seam x y (C 0)) (insert (chip x q h) J))
    (t + chip x q h - tax S x + seam x y (C 0)) 0

lemma take {v : U.F.Op P.F ∅ 0} (st : ∀ g, v.Stirs U.spin P.spin g)
    (p : R.Pulse U J) (pass : R.Pulse P J)
    (g : m.Glides (Envoy S)) (turn : m.Turns S P.spin w)
    (t) (a : R.Source U J t) :
    P.take (coev P m x y (tax S x) (C 0)) J t 2 (fun l =>
      (v.every _ _).H (2-1)
        (sample (R.z U) J (chip x q h) _ t (tax S x) (a l))) =
      ∑ i : Fin w.n, P.take (coev P m x y (petit S x) (C i.succ)) J t 2 (fun l =>
        (v.every _ _).H (2-1) (feed p R.le (R.u U) t i (a l))) := by
  have pad (i : Fin w.n) (j l) :
      (coev P m x y (petit S x) (C i.succ) j l).Padded :=
    g.padded (R.small i).nonneg (R.small i) (R.double i) j.1 (j.2,l)
  have eq := mpop_sample p pass R.le (tether_single st _ R.den)
    (fun i => tether_single st _ (R.coef i)) pad (R.refills pass g turn) t a
  unfold Hull.take
  simp only [LinearMap.comp_apply]
  rw [eq, map_sum]

lemma win {d : Dock U P X} {gp : Gambit P.F (D × ι)} {gx : Gambit X.F (D × ι)}
    {wt : Wind Unit} {p : Panel K} {π : I.Blocks} {Use}
    (rock : d.Rocks Use) (rp : gp.Right S P.spin w wt) (rx : gx.Right S X.spin w wt)
    (su : R.Pulse U J) (sp : R.Pulse P J) (sx : R.Pulse X J)
    (pen : ∀ i : Fin w.n, Pencil π p.P (C i.succ))
    (t) (a : R.Source U J t) :
    let v := fun l => sample (R.z U) J (chip x q h) _ t (tax S x) (a l)
    (P.take (coev P gp.r x y (tax S x) (C 0)) J t 2 (fun l => d.pH _ _ _ (v l)),
      X.take (coev X gx.r x y (tax S x) (C 0)) J t 2 (fun l => d.xH _ _ _ (v l))) ∈
        (standard p S π d gp.r gx.r x y).gamma J t 2 := by
  have pair {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
      (f : Fin w.n → A) (g : Fin w.n → B) :
      (∑ i, f i, ∑ i, g i) = ∑ i, (f i, g i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  dsimp only [Dock.pH, Dock.xH]
  rw [R.take rock.pStirs su sp rp.league_r.glides rp.turns_r,
    R.take rock.xStirs su sx rx.league_r.glides rx.turns_r,
    pair]
  apply Submodule.sum_mem
  intro i _
  exact (standard p S π d gp.r gx.r x y).lift
    (s := J) (d := t) (i := 2) (A := C i.succ) (pen i)
    (fun l => feed su R.le (R.u U) t i (a l))

end Riff
end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

/-!
## Gliding feedback through a generator
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Scale Studio Studio.Fabric CX

section
namespace Studio.Fabric.Op.Rhyme

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {b d e f r : D}

lemma cut {v : F.Op G K r} {u : F.Op F K f} {m : G.Op G K f}
    (h : v.Rhyme u m) (sub : K ⊆ L) :
    (v.cut sub).Rhyme (u.cut sub) (m.cut sub) := by
  unfold Rhyme at *
  rw [← cut_comp, ← cut_comp, h]
  exact restrict_pay ..

variable {v : F.Op G ∅ 0} {u : F.Op F ∅ f} {m : G.Op G ∅ f}

lemma every (h : v.Rhyme u m) (eq : d+f ≤ e) (i) (x) :
    ((m.cut (Set.empty_subset K)).map eq).H i ((v.every K d).H i x) =
      (v.every K e).H i (((u.cut (Set.empty_subset K)).map eq).H i x) :=
  (h.cut (Set.empty_subset K)).squareH (add_zero d).le eq eq (add_zero e).le i x

lemma shift {g : G.Op G {b} r} (reg : G.Monic K b)
    (h : g.Rhyme (m.cut (Set.empty_subset _)) (m.cut (Set.empty_subset _)))
    (de : d+f ≤ e) (pp : d-r+b+f ≤ e-r+b) (i x) :
    ((m.cut (Set.empty_subset K)).map de).H i (g.pop K d i x) =
      g.pop K e i (((m.cut (Set.empty_subset _)).map pp).H (i-1) x) := by
  have pb : d+b+f ≤ e+b := by rw [add_right_comm]; exact add_le_add_left de b
  have rh := h.cut (layer b K)
  rw [cut_cut] at rh
  unfold pop
  simp only [LinearMap.comp_apply]
  rw [m.cut_delta _ (reg.pierce.add d) (reg.pierce.add e) de pb (sub_add_cancel i 1),
    rh.squareH _ pb pp (bill ..)]

end Studio.Fabric.Op.Rhyme
end

namespace Regen

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point} {D ι : Type}
variable {U P X : Hull E I K}
variable {J : Set (HD I K)}

lemma glide [Fintype ι] {v : U.F.Op P.F ∅ 0}
    {b f r d t : HD I K} {g : Matrix D ι (P.F.Op P.F {b} r)}
    {u : U.F.Op U.F ∅ f} {m : P.F.Op P.F ∅ f}
    (reg : P.F.Monic J b)
    (st : v.Stirs U.spin P.spin I.τ)
    (sg : ∀ j l, (g j l).Stirs P.spin P.spin I.τ)
    (nat : v.Rhyme u m)
    (calm : ∀ j l, (g j l).Rhyme (m.cut (Set.empty_subset _)) (m.cut (Set.empty_subset _)))
    (hs : Spread I.τ J) (hb : Laid I.τ b) (hr : Laid I.τ r) (ht : Laid I.τ t)
    (de : d+f ≤ t) (pp : d-r+b+f ≤ t-r+b) {i : ℤ}
    {x : ι → U.co (insert b J) (d-r+b) (i-1)}
    {z : ι → U.co (insert b J) (t-r+b) (i-1)}
    (he : ∀ l, U.τH _ _ (i-1) (((u.cut (Set.empty_subset _)).map pp).H (i-1) (x l)) =
      U.τH _ _ (i-1) (z l)) :
    (fun j => P.τH _ _ i (((m.cut (Set.empty_subset _)).map de).H i
      (Op.mpop g J d i (fun l => (v.every _ _).H (i-1) (x l)) j))) =
      P.take g J t i (fun l => (v.every _ _).H (i-1) (z l)) := by
  let fwd (l) := ((u.cut (Set.empty_subset _)).map pp).H (i-1) (x l)
  let lift (w : ι → U.co (insert b J) (t-r+b) (i-1)) :=
    fun l => (v.every _ _).H (i-1) (w l)
  have stir w :
      P.take g J t i (lift w) =
        Op.mpop g J t i (fun l => P.τH _ _ _ (lift w l)) :=
    (P.take_stirs g _ sg hs ht hb hr i (lift w)).symm
  refine Eq.trans (b := P.take g J t i (lift fwd)) ?_ ?_
  · funext j
    change _ = P.τH _ _ i (Op.mpop g J t i (lift fwd) j)
    apply congrArg
    rw [Op.mpop_apply, map_sum, Op.mpop_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(calm j l).shift reg de pp, nat.every]
  · change _ = P.take g J t i (lift z)
    rw [stir, stir]
    apply congrArg
    funext l
    have sq (y : U.co (insert b J) (t-r+b) (i-1)) :
        P.τH _ _ _ ((v.every _ _).H _ y) =
          (v.every _ _).H _ (U.τH _ _ _ y) :=
      (st.cut _).H (add_zero _).le ((ht.sub hr).add hb) ((ht.sub hr).add hb) _ y
    unfold lift fwd
    rw [sq, he, sq]

variable {gp : Gambit P.F (D × ι)} {S : Finset (Place ℚ)}
variable {x y : ℕ} {B : HS I K}
variable [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

lemma roll_glide {v : U.F.Op P.F ∅ 0}
    {f d t r : HD I K}
    {u : U.F.Op U.F ∅ f} {m : P.F.Op P.F ∅ f}
    (reg : P.F.Monic J (seam x y B))
    (league : gp.r.League S P.spin) (calm : gp.Calm S m) (env : Envoy S x y B r)
    (st : ∀ g, v.Stirs U.spin P.spin g)
    (nat : v.Rhyme u m)
    (hs : Spread I.all J) (hb : Laid I.all B) (hr : Laid I.all r) (ht : Laid I.all t)
    (de : d+f ≤ t) (pp : d-r+seam x y B+f ≤ t-r+seam x y B) {i : ℤ}
    {a : ι → U.co (insert (seam x y B) J) (d-r+seam x y B) (i-1)}
    {z : ι → U.co (insert (seam x y B) J) (t-r+seam x y B) (i-1)}
    (he : ∀ l, U.τH _ _ (i-1) (((u.cut (Set.empty_subset _)).map pp).H (i-1) (a l)) =
      U.τH _ _ (i-1) (z l)) :
    (fun j => P.τH _ _ i (((m.cut (Set.empty_subset _)).map de).H i
      (Op.mpop (Rotor.gCount (gp.r.move x y B r)) J d i
        (fun l => (v.every _ _).H (i-1) (a l)) j))) =
      P.take (coev P gp.r x y r B) J t i
        (fun l => (v.every _ _).H (i-1) (z l)) :=
  glide (g := coev P gp.r x y r B) reg (st _)
    (fun j l => league.stirs env (hb.of_all _) (hr.of_all _) j.1 (j.2,l))
    nat
    (fun j l => calm.calm_r env j.1 (j.2,l))
    (hs.of_all _) ((hb.seam x y).of_all _) (hr.of_all _) (ht.of_all _) de pp he

end Regen
end OAI.NumberTheory.Langlands.BlochKato.TP
