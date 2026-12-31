module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tempo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Radio

/-!
# Producing calibrated actions from tuned windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric

namespace Local
variable {S : Stalks p}

theorem Tuned.dc {X : DC E.R} (φ : ScriptWord p →+* End X)
    {r : Stalks.Depth} {deep : ℝ → Submodule E.R X}
    (t : Tuned S r ((End.fRing X).comp φ) deep) :
    ∃ τ : Light p →+* End X,
      S.Flash r ((End.fRing X).comp φ) ((End.fRing X).comp τ) ∧
      Tempo r deep ((End.fRing X).comp τ) := by
  obtain ⟨s,f,h,k⟩ := t
  let τ (z) : End X :=
    ⟨f z, ?_, ?_⟩
  let m : Light p →+* End X :=
    { toFun := τ
      map_one' := Hom.ext (map_one f)
      map_zero' := Hom.ext (map_zero f)
      map_add' := fun a b => Hom.ext (map_add f a b)
      map_mul' := fun a b => Hom.ext (map_mul f a b) }
  exact ⟨m,h,k⟩
  · exact h.inter h s X.d (fun a => (φ a).d_f) z
  · exact fun i => h.inter h s (X.p i) (fun a => (φ a).p_f i) z

/-- Window depth: vanishing through the indicated width. -/
def headKer (ht : 0 ≤ t) (d : D) (s : ℝ) :
    Submodule E.R (F.slot {e t} d) :=
  LinearMap.ker (F.winShort e d (s:=min (max s 0) t)
    (le_min (le_max_right _ _) ht) (min_le_right _ _)).f

theorem headKer_test {u : ℝ} (hu : 0 ≤ u) (le : u ≤ t) (eq : min (max s 0) t = u) (x) :
    x ∈ headKer F e (hu.trans le) d s ↔ (F.winShort e d hu le).f x = 0 := by
  subst u
  rfl

theorem headKer_at (hs : 0 ≤ s) (le : s ≤ t) (x) :
    x ∈ headKer F e (hs.trans le) d s ↔ (F.winShort e d hs le).f x = 0 :=
  headKer_test F e hs le (by rw [max_eq_left hs,min_eq_left le]) x

theorem shortCover (hs : 0 ≤ s) (le : s ≤ t) : F.Covers {e t} {e s} :=
  fun d => (F.winShortTo e d hs le).den

namespace Act
variable {F} {G : Globe} {n : Pin →+o D} (A : Act G F n) (cl : Clear F n)

abbrev recv (k : Focus F n (⊤ : Spot p) K) (d : D) :
    ScriptWord p →+* Module.End E.R (F.slot K d) :=
  (End.fRing _).comp (A.tune cl k d)

def Audible (S : Stalks p) : Prop :=
  ∀ {t : ℝ} (ht : 0 ≤ t) (d : D),
    Tuned S ⟨t,ht⟩ (A.recv cl (Focus.timed ht) d) (headKer F (timer p n) ht d)

structure OnAir (S : Stalks p) (l : Lit p F (timer p n)) : Prop where
  firm {t : ℝ} (ht : 0 ≤ t) (d : D) : E.Firm (F.slot {timer p n t} d)
  flash {t : ℝ} (ht : 0 ≤ t) (d : D) :
    S.Flash ⟨t,ht⟩ (A.recv cl (Focus.timed ht) d) ((End.fRing _).comp (l.win d ht))
  tempo {t : ℝ} (ht : 0 ≤ t) (d : D) :
    Tempo ⟨t,ht⟩ (headKer F (timer p n) ht d) ((End.fRing _).comp (l.win d ht))

variable {A cl}

theorem Audible.onAir (aud : A.Audible cl S) : ∃ l, A.OnAir cl S l := by
  choose f h t using fun s (hs : 0 ≤ s) d => Tuned.dc _ (aud hs d)
  let w : Window p F (timer p n) :=
    { win := fun d s hs => f s hs d
      up := ?_
      short := ?_ }
  exact ⟨w.lit,(fun hs d => (aud hs d).1),
    by intros; rw [w.lit_win]; exact h ..,
    by intros; rw [w.lit_win]; exact t ..⟩
  · intro d c le s hs
    exact (h s hs d).inter (h s hs c) (aud hs c).1 (F.up _ le).f (A.tune_up cl _ le)
  · intro d s u hs le
    exact (h u (hs.trans le) d).inter (h s hs d) (aud hs d).1 _
      (A.tune_res cl _ (shortCover F _ hs le) d)

namespace OnAir
variable {l : Lit p F (timer p n)} (h : A.OnAir cl S l)
include h

theorem speed : l.Speed := by
  constructor
  · intro d U b hb t ht fast
    exact Hom.ext_apply ((h.tempo ht d).send U b hb fast)
  · intro d U b hb s t hs le slow x hx
    apply (l.window.short d hs le U.ind x).symm.trans
    exact (headKer_at F _ hs le _).mp ((h.tempo _ d).ker U b hb hs le slow x hx)
  · intro d U b hb s t hs le slow x hx
    exact (h.tempo _ d).image U b hb hs le slow x ((headKer_at F _ hs le _).mpr hx)

theorem placed : l.Placed := by
  apply Lit.placed_of_win cl
  intro U d t ht
  have e := (h.flash ht d).spot U
  apply (End.fRing_injective _)
  unfold recv at e
  rw [RingHom.comp_apply,RingHom.comp_apply,A.tune_bit] at e
  exact e

set_option backward.isDefEq.respectTransparency.types false in
theorem jump
    (kill : ∀ t, 0 ≤ t → ∀ d (x : F.slot {timer p n t} d), p • x = 0) :
    A.Jump cl l := by
  intro t ht J U j
  apply Op.ext_diag
  intro d
  rw [Op.mul_diag,Op.mul_diag,Lit.operator_diag,Lit.operator_diag]
  have e := (h.flash ht d).jump (kill t ht d) J U j
  unfold recv at e
  simp only [RingHom.comp_apply, tune_eq, J.map_left,J.map_right,radio_pen] at e
  apply End.fRing_injective _
  rw [map_mul,map_mul]
  simp only [← Op.diagRing_apply, J.map_left,J.map_right]
  exact e

theorem inter {H : Fabric E.R D} {B : Act G H n} {cl' : Clear H n}
    {l' : Lit p H (timer p n)} (h' : B.OnAir cl' S l')
    {f : F.A ⟶d H.A}
    (free : ∀ᶠ i in Filter.atTop, ∀ m,
      f.comp (A.run (G.op i m)) = (B.run (G.op i m)).comp f)
    {r} (t : F.Carries H f r) :
    l.Inter l' (t.op ∅) := by
  apply Lit.inter_test
  intro u hu
  rw [show insert (timer p n u) ∅ = ({timer p n u} : Set D) by simp]
  intro i c d _ _ le z x
  rw [t.restrict_op]
  exact (h.flash hu c).inter_limit (h'.flash hu d) (h'.firm hu d)
    ((t.op _).map le).f z x (A.tune_fresh cl _ B cl' _ free t le S z x)

theorem tends (k : Focus F n (⊤ : Spot p) K) (z x) :
    E.Rides (Stalks.filter p) (fun i => (A.tune cl k d (S.script z i)).f x)
      ((l.act (k.allSeen d) z).f x) := by
  obtain ⟨t,ht,g⟩ := _root_.id k
  have j : F.Covers {timer p n t} K := Covers.singleton g
  obtain ⟨x,rfl⟩ := j.surj d x
  have r := ((h.flash ht d).tends z x).map (j.map d).f
  have e := l.natural (F.seen_win _ ht) (k.allSeen d) le_rfl (j.to d) z x
  unfold Covers.map
  rw [← e]
  exact r.congr (Filter.Eventually.of_forall fun i => A.tune_res cl _ j d _ x)

theorem comm {e} {l' : Lit p F e} (bright : A.Bright l')
    (firm : ∀ d t, 0 ≤ t → E.Firm (F.slot {e t,timer p n t} d)) :
    l'.Comm l := by
  apply Lit.comm_test
  intro d t ht seen seen' z y
  have a : F.AllSeen e {e t,timer p n t} := fun _ => F.seen_insert _ ht
  have k : Focus F n (⊤ : Spot p) {e t,timer p n t} := Focus.mem ht (.inr rfl)
  refine Hom.ext_apply fun x => ?_
  apply (firm d t ht).align ((h.tends k y x).map (l'.act seen z).f) (h.tends k y _)
  intro i
  have c := (bright.radio_comm cl k a z (S.script y i)).map (Op.diagRing d)
  simp only [Op.diagRing_apply,Lit.operator_diag] at c
  exact congrArg (fun f => (Hom.f f) x) c.eq

end OnAir
end Act

omit [IsOrderedAddMonoid D] in
theorem slot_kill (B : Spools E.R D) {n : ℕ} {M : Coef} (kill : ∀ x : M, n • x = 0)
    (x : (B.F M).slot K d) : n • x = 0 := by
  have e : n • (AddMonoidHom.id M) = 0 := by ext; simp [kill]
  have i := B.slot_nsmul n (AddMonoidHom.id M) K d
  rw [e,B.slot_zero,B.slot_id] at i
  exact congrArg (fun f => Hom.f f x) i.symm

def Chimes.OnAir
    {B : Spools E.R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}
    {C : Carillon B n G} (L : Chimes C) (st : ∀ p [Fact p.Prime], Stalks p) : Prop :=
  ∀ p [Fact p.Prime] i M (m : PPrimary p M),
    (C.act i M).OnAir (C.clear i M) (st p) ((L.clock p M m).lit i)

theorem Carillon.chimes_of_audible
    {B : Spools E.R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}
    (C : Carillon B n G) (st : ∀ p [Fact p.Prime], Stalks p)
    (taylor : ∀ i M, (C.act i M).Taylor (C.clear i M))
    (aud : ∀ p [Fact p.Prime] i M, PPrimary p M → (C.act i M).Audible (C.clear i M) (st p))
    (firm : ∀ p [Fact p.Prime] i j, i ≠ j → ∀ M, PPrimary p M → ∀ d t, 0 ≤ t →
      E.Firm ((B.F M).slot {timer p (n i) t, timer p (n j) t} d)) :
    ∃ L : Chimes C, L.OnAir st := by
  have w : ∀ p [Fact p.Prime] i M, PPrimary p M →
      ∃ l, (C.act i M).OnAir (C.clear i M) (st p) l :=
    fun p _ i M m => Act.Audible.onAir (aud p i M m)
  choose l h using w
  let c (p) [Fact p.Prime] (M) (m : PPrimary p M) : Clock p (B.F M) n :=
    { lit := fun i => l p i M m
      speed := fun i => (h p i M m).speed
      place := fun i => (h p i M m).placed
      comm := by
        intro i j
        by_cases ne : i = j
        · subst j; exact Lit.Comm.refl _
        refine (h p j M m).comm ?_ (firm p i j ne M m)
        intro x a t
        exact (h p i M m).inter (h p i M m) (C.free_run i j M x) t }
  exact ⟨⟨taylor,c,
    fun p _ i M k => (h p i M _).jump (fun _ _ _ => slot_kill B k),
    fun p _ i _ _ m n _ => (h p i _ m).inter (h p i _ n)⟩,h⟩
