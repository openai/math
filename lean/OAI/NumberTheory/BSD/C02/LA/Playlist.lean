module
public import OAI.NumberTheory.BSD.C02.LA.Playback
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Tent.Drawing
import OAI.NumberTheory.BSD.C02.Guard.Rounds
import OAI.NumberTheory.BSD.C02.LA.Control
import OAI.NumberTheory.BSD.C02.LA.Walk
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Recording the staff, model and requests

The last step of local approximation. We work in each trial
and coda. At the full batch count, on the repeated label row
of a register, each funded note gives a point. We use the
compatibility of these points with the row operations, and
the energy formula for distances, to satisfy the geometry
requirements for recording.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.LA
open HeckeWeil AR Ent Sample
open scoped RankCircuits

variable {B : Bench} {R : Run B}
variable {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}
variable (T : Trial R v l I) (c : Coda T.cv D)

abbrev web := c.W.toRowWeb.pull T.time

variable {A J : Reg B.size.ent} {z s t : ℝ}

def hint (A : Reg B.size.ent) (x : Note v.val.1 (letter A)) : web T c 1 (B.grid.label A) :=
  point T c 0 x

def track (A : Reg B.size.ent) (x : ∀ v : B.V, Note v.val.1 (letter A)) (t : ℝ) :
    web T c 1 (B.grid.label A) :=
  T.path c (Duo.ofNotes B x) ((l:ℝ) * t)

abbrev staves (B : Bench) (A : Reg B.size.ent) (v : B.V) := Note.staff v.val.1 (letter A) 1

def line : Line B (web T c) := fun A => track T c A (staves B A)

lemma hint_origin (A) : hint T c A (Note.origin _ _) = 0 :=
  point_origin T c 0 _

lemma track_eq (x : ∀ v : B.V, Note v.val.1 (letter A)) (ht : 0 < t) :
    track T c A x t = hint T c A ((x v).dilate t) := by
  have : (0:ℝ) < l := l.2
  unfold track
  rw [path_ofNotes T c x (mul_pos this ht), mul_div_cancel_left₀ _ this.ne']
  rfl

lemma line_zero (A) : line T c A 0 = 0 := by
  unfold line track
  rw [mul_zero, T.path_zero]

lemma line_pos (A) (ht : 0 < t) :
    line T c A t = hint T c A (Note.staff _ _ t) := by
  rw [line, track_eq T c _ ht]
  unfold staves
  rw [Note.dilate_staff, mul_one]

section
variable {W : RowWeb Time D} {a b d : Row Time}

private lemma reindex_trans (p : Row.Iso a b) (q : Row.Iso b d) (x : W 1 a) :
    W.reindex (p.trans q) x = W.reindex q (W.reindex p x) :=
  W.move_trans (.refl 1) (.refl 1) p q x

private lemma conjugate (p : Row.Iso a b) (q : Row.Iso b b) (x : W 1 a)
    (h : W.reindex q (W.reindex p x) = W.reindex p x) :
    W.reindex (p.trans (q.trans p.symm)) x = x := by
  rw [reindex_trans, reindex_trans, h, ← reindex_trans,
      show p.trans p.symm = Row.Iso.refl a from funext fun i => (p i).self_trans_symm]
  exact W.move_refl x

end

abbrev Staff (B : Bench) := ∀ (v : B.V) (A), (staves B A v).Ray B.size A.rate

lemma staffFund (hs : Staff B) (v : B.V) (A : Reg B.size.ent) (ht : 0 ≤ t) :
    (Note.staff v.val.1 (letter A) t).Funded B.size (t^2 * A.rate) := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa using Note.funded_staff_zero v.val.1 (letter A) B.size
  · simpa only [staves, Note.dilate_staff, mul_one] using (hs v A).funded t ht

-- Slot products and register products can differ on the Fintype field.
abbrev glue {M : Scale} (A J : Reg M.ent) :
    Row.Iso (letter A * letter J) (letter (A ×ₑ J)) :=
  fun _ => Equiv.refl _

section
variable [PairAPI] (hr : R.Honest)
include hr

section hint
variable {x y : Note v.val.1 (letter A)} {x' : Note v.val.1 (letter J)}

lemma len_hint (hx : x.Funded B.size s) :
    len (hint T c A x) = 0 :=
  len_point T c 0 hr hx

lemma hint_reindex (hx : x.Funded B.size s) (g : Gate A J) :
    hint T c J (x.reindex (show Row.Iso (letter A) (letter J) from g)) = (web T c).reindex (B.grid.map g) (hint T c A x) := by
  refine Eq.trans ?_ (c.W.pull_reindex _ _ _).symm
  exact point_reindex T c 0 hr hx (A' := letter J) g

lemma hint_prod (hx : x.Funded B.size s) (hx' : x'.Funded B.size t) :
    hint T c (A ×ₑ J) ((x.prod x').reindex (glue A J)) = (web T c).reindex (B.grid.zip A J)
      ((web T c).ltensor (hint T c A x) (hint T c J x')) := by
  unfold web
  rw [c.W.pull_reindex, c.W.pull_ltensor]
  refine (point_reindex T c 0 hr (hx.prod hx') (glue A J)).trans ?_
  rw [point_prod T c 0 hr hx hx', ← c.W.perm_trans]; rfl

variable [MomentAPI]

lemma hint_dist (hx : x.Funded B.size s) (hy : y.Funded B.size t)
    (h : Note.Energy B.size x y z) :
    dist (hint T c A x) (hint T c A y) ^ 2 = (l:ℝ)^2 * z := by
  refine (dist_sq T c 0 hr hx hy h).trans ?_
  simp

lemma hint_eq (hx : x.Funded B.size s) (hy : y.Funded B.size t)
    (h : Note.Energy B.size x y 0) :
    hint T c A x = hint T c A y :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp ((hint_dist T c hr hx hy h).trans (mul_zero _)))

lemma hint_pair (hx : x.Funded B.size s) (hx' : x'.Funded B.size t)
    (g : Gate (A ×ₑ J) (A ×ₑ J))
    (h : Note.Energy B.size (x.prod x') ((x.prod x').reindex g) 0) :
    let u := (web T c).ltensor (hint T c A x) (hint T c J x')
    (web T c).reindex (pairIso B g) u = u := by
  apply conjugate
  have hm := (hx.prod hx').reindex (glue A J)
  rw [← hint_prod T c hr hx hx', ← hint_reindex T c hr hm g]
  symm
  exact hint_eq T c hr hm (hm.reindex (show Row.Iso (letter (A ×ₑ J)) (letter (A ×ₑ J)) from g)) (h.reindex (glue A J))

lemma hint_emits (hx : x.Funded B.size s) (hx' : x'.Funded B.size t)
    {f : Value A J} (h : x.Emits f x') :
    Emits B (web T c) (hint T c A x) f (hint T c J x') :=
  hint_pair T c hr hx hx' _ h

end hint

variable [MomentAPI]

lemma line_eq (A) (ht : 0 ≤ t) :
    line T c A t = hint T c A (Note.staff _ _ t) := by
  rcases ht.eq_or_lt with rfl|ht
  · have f := Note.funded_staff_zero v.val.1 (letter A) B.size
    rw [line_zero, hint_eq T c hr f (Note.funded_origin ..) f.left, hint_origin]
  · exact line_pos T c A ht

lemma lineage (hs : Staff B) :
    Lineage B (web T c) l (line T c) where
  zero := line_zero T c
  center A {_} _ := len_path_ofNotes T c _ (fun v => hs v A) hr _
  speed A {_ _} h k := by
    refine (path_dist_sq T c _ (fun v => hs v A) hr
      (mul_nonneg (show (0:ℝ) < l from l.2).le h) (mul_nonneg (show (0:ℝ) < l from l.2).le k)).trans ?_
    rw [← mul_sub, mul_pow, mul_assoc]
  act {A J} g {_} h := by
    rw [line_eq T c hr A h, line_eq T c hr J h,
        ← hint_reindex T c hr (staffFund hs v A h) g]
    exact point_splice T c 0 hr
      ((staffFund hs v A h).reindex (show Row.Iso (letter A) (letter J) from g))
      (staffFund hs v J h) (fun n _ _ =>
        Silk.splice_staff_reindex _ (letter A n) (letter J n) _ (g n))
  ten A J {_} h := by
    rw [line_eq T c hr A h, line_eq T c hr J h, line_eq T c hr (A ×ₑ J) h,
      ← hint_prod T c hr (staffFund hs v A h) (staffFund hs v J h)]
    exact point_splice T c 0 hr
      (((staffFund hs v A h).prod (staffFund hs v J h)).reindex (glue A J))
      (staffFund hs v (A ×ₑ J) h) (fun n _ _ =>
        ((Silk.splice_staff_kron _ (letter A n) (letter J n) _).reindex _).trans
          (Silk.splice_staff_reindex _ _ _ _ (glue A J n)))
  ctrl {A J} f {_ _} h k := by
    have h' := h.trans k
    rw [line_eq T c hr A h', line_eq T c hr J h]
    exact hint_pair T c hr (staffFund hs v A h') (staffFund hs v J h) _
      ((Note.staff_tilt _ (letter A) (letter J) f h k).energy
        ((staffFund hs v A h').prod (staffFund hs v J h)))
  ea {_ _ _ _ _} x f p {t} h := by
    refine Guard.ea T c t (l:ℝ) (fun A => line T c A t) ?_ x f p
    intro U
    have hu := staffFund hs v U h
    exact ⟨reprise T 0 hu.fits, fun _ => rfl, (aligned T c 0 hr hu).right, line_eq T c hr U h⟩

section
variable {d : Diorama B.size.ent} (k : Sketch v.val.1 B.size d)

def portrait : Picture B (web T c) d :=
  fun _ x => hint T c _ (k.nonempty x).choose

lemma portrait_eq {i} {x : d.Pt i} {a} (ha : a ∈ k.reps x) :
    portrait T c k i x = hint T c (d.lab i) a := by
  have h := (k.nonempty x).choose_spec
  exact hint_eq T c hr (k.funded h) (k.funded ha) (k.self x ▸ k.energy h ha)

lemma accurate : Accurate B (web T c) l (line T c) (portrait T c k) where
  center i x := len_hint T c hr (k.funded (k.nonempty x).choose_spec)
  dist_sq x y := by
    have hx := (k.nonempty x).choose_spec
    have hy := (k.nonempty y).choose_spec
    exact hint_dist T c hr (k.funded hx) (k.funded hy) (k.energy hx hy)
  anchor i {_} h := by
    rcases h.eq_or_lt with rfl|ht
    · rw [portrait_eq T c hr k (k.origin i), line_zero, hint_origin]
    · rw [portrait_eq T c hr k (k.anchor i ht), line_pos T c _ ht]
  shear h := by
    obtain ⟨a,ha,b,hb,hab⟩ := k.shear h
    rw [portrait_eq T c hr k ha, portrait_eq T c hr k hb]
    exact hint_emits T c hr (k.funded ha) (k.funded hb) hab
end

variable {d : B.F.Pl → Diorama B.size.ent} {G : Set (Set (Request d))}
variable (k : Portfolio B d G)

lemma answer (g : G) :
    Answer B (web T c) l (k.request g) v (portrait T c (k.sketch v))
      (track T c _ (k.X g)) where
  center _ := len_path_ofNotes T c _ (k.ray g) hr _
  size_sq ht := by
    refine le_of_eq ((radius_sq T c _ (k.ray g) hr (mul_pos l.2 ht).le).trans ?_)
    rw [mul_pow, mul_assoc]
  lower ht := by
    rw [track_eq T c _ ht, ← hint_origin]
    have h := (k.ray g v).funded _ ht
    exact hint_emits T c hr h (Note.funded_origin ..) (h.emits_origin _)
  emits ht i y f hy := by
    obtain ⟨a, ha, h⟩ := k.emits g v _ ht i y f hy
    rw [track_eq T c _ ht, portrait_eq T c hr _ ha]
    exact hint_emits T c hr ((k.ray g v).funded _ ht) ((k.sketch v).funded ha) h

lemma recording [Timbre]
    (P : Album B) (hc : P.Covers R)
    (hx : ∀ g : G, (Duo.ofNotes B (k.X g)).Realized R →
      P.plays (Duo.ofNotes B (k.X g)) (k.request g).price) :
    Nonempty (Recording R P d G) :=
  ⟨{
    anchor := Duo.staff B
    anchor_play A := hc.staff A (realized_ofNotes hr (staves B A) (fun v => k.staff v A))
    chosen := k.request
    mem := k.mem
    X g := Duo.ofNotes B (k.X g)
    X_play g := hx g (realized_ofNotes hr _ (k.ray g))
    lineage T _ c := lineage T c hr k.staff
    records T _ c := ⟨_, accurate T c hr (k.sketch _), answer T c hr k⟩
  }⟩

end

open Tent

lemma solution [Timbre] [Drawing] [PairAPI] [MomentAPI]
    (hr : R.Honest)
    (a : ∀ v : B.F.Pl, Tower v)
    (P : Album B) (hc : P.Covers R) :
    Nonempty (Recording R P (diorama B.size a) (goals B.C B.size a)) := by
  let G := goals B.C B.size a
  choose q w e using fun g : G => g.property
  choose bud displays using fun g => Drawing.bud_exists (q g)
  choose N hw room using fun g => (q g).exists_room B.S (max (w g) ((q g).B.h * Real.log 2))
  choose k sk using Drawing.sketch B.size a
  let portfolio : Portfolio B (diorama B.size a) G := {
    staff v := Drawing.staff_ray v.val B.size
    sketch v := k v.val
    request g := (q g).request a B.C (N g)
    mem g := e g ▸ ⟨N g, (le_max_left ..).trans (hw g).le, rfl⟩
    X g v := (bud g).X (N g) v.val
    ray g v := Drawing.X_ray (displays g) (room g v.val v.property)
    emits g v _ ht _ _ _ hy := sk _ (displays g) (room g v.val v.property) ht hy
  }
  refine recording hr portfolio P hc fun g => ?_
  exact hc.X (q g) _ (displays g) (N g) (fun v => room g v.val v.property)
    ((le_max_right ..).trans_lt (hw g))

public theorem playback [Timbre] [Drawing] [PairAPI] [MomentAPI] : Playback :=
  ⟨fun _ _ => solution⟩

end OAI.NumberTheory.BSD.C02.LA
