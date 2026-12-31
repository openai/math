module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Talk

/-!
# Arrow readings
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}
  {I J K : Finset ℕ} {A B C : Pack D} {t : Times} {S : Stage D c.toll}
  {x : Verse X D I} {y : Verse X D J}

/-- A high sender with drop, as used in packed arrows.
Independent of stage. -/
structure Pilot (I : Finset ℕ) (t : Times) (C A : Pack D) : Prop where
  high : C.High I t
  drop : D.δ / 2 ≤ C.refTime t - A.refTime t

lemma Pilot.margin (p : Pilot I t C A) (a : Seat D c.toll) :
    C.Score I t (a.d.trig + D.η) :=
  p.high.weaken (by linarith [a.d.trig_ub,D.scales])

lemma Pilot.flight (p : Pilot I t C A) : Flight S I t C A :=
  ⟨p.high.weaken (by linarith [(S.seat C).d.low_ub,D.scales]),p.drop⟩

lemma Pilot.witness (p : Pilot I t C A) (hq : C.q < A.q) :
    Witness S I t A C :=
  ⟨p.high.weaken (by linarith [(S.seat A).d.trig_ub,D.scales]),hq,p.drop⟩

lemma Pilot.after (p : Pilot I t C B) (drop : 0 ≤ B.refTime t - A.refTime t) :
    Pilot I t C A :=
  ⟨p.high,by linarith [p.drop]⟩

lemma Pilot.restrict (p : Pilot J t C A) (ci : C.U ⊆ I) (ij : I ⊆ J) :
    Pilot I t C A :=
  ⟨p.high.restrict ci ij,p.drop⟩

lemma Pilot.ne (p : Pilot I t C A) : C ≠ A := by
  rintro rfl; linarith [p.drop,D.δ_pos]

lemma Talk.compare (h : Talk S x) (ij : I ⊆ J) (fj : J ⊆ D.base)
    (b : Pilot I t B A) (k : Pilot I t C A) :
    rp X ij (x B) - rp X ij (x C) ∈ hush X J t (S.spot J A .all) := by
  rcases lt_trichotomy B C with lt|rfl|lt
  · exact sub_flip (k.flight.compare ij fj lt (b.margin _) (h C))
  · simp
  · exact b.flight.compare ij fj lt (k.margin _) (h B)

lemma find_pilot (p : A.Possible J t)
    (ij : I ⊆ J) (fi : I ⊆ D.base) (ni : I.Nonempty) (inbound : ¬ A.U ⊆ I) :
    ∃ C, Pilot I t C A ∧ (A.r ∈ I → C.q < A.q) ∧
      ∀ u, Near J t D.σ u → Pilot I u C A := by
  obtain ⟨C,s,d,q⟩ := p.incoming fi ni ij inbound
  refine ⟨C,⟨s.weaken (by linarith [D.scales]),by linarith [D.scales]⟩,
    q,fun u n => ⟨(n.restrict ij).score s (by linarith [D.scales]), ?_⟩⟩
  linarith [Pack.drop_perturb (B:=C) (n.lag p.root (ij s.root)),D.scales]

/-- Full prescription at one receiving cell.
Dependence on stage is exclusively through the area. -/
structure Cast (ij : I ⊆ J) (x : Verse X D I)
    (A : Pack D) (U : Area) (v : ambient X J) : Prop where
  outside : A.U ⊆ I → v - rp X ij (x A) ∈ zeroOn X J U
  packed : ¬ A.U ⊆ I → ∀ t C, Pilot I t C A →
    v - rp X ij (x C) ∈ hush X J t U

variable {ij : I ⊆ J} {U V : Area} {v : ambient X J}

lemma Cast.down (h : Cast ij x A U v) (le : V ≤ U) :
    Cast ij x A V v :=
  ⟨fun ai => zeroOn_down le (h.outside ai),
   fun n t C p => hush_down le (h.packed n t C p)⟩

lemma Talk.cast (h : Talk S x) (ij : I ⊆ J) (fj : J ⊆ D.base)
    (ni : I.Nonempty) (A : Pack D) :
    ∃ v, Cast ij x A (S.spot J A .all) v := by
  by_cases ai : A.U ⊆ I
  · exact ⟨rp X ij (x A), fun _ => by simp,fun n => (n ai).elim⟩
  let R t v := ∀ C, Pilot I t C A → v - rp X ij (x C) ∈ hush X J t (S.spot J A .all)
  have choose := fun (t) (k : Here J t (S.spot J A .all)) =>
    find_pilot k.possible ij (ij.trans fj) ni ai
  obtain ⟨v,hv⟩ := c.solve_local (U:=S.spot J A .all) (c.loose fj) R (by
    intro t k a b hb
    obtain ⟨C,p,_⟩ := choose t k
    exact ⟨fun ha => sub_chain (ha C p) (sub_flip (hb C p)),
      fun e B u => sub_chain e (hb B u)⟩) (by
    intro t k
    obtain ⟨C,_,_,stable⟩ := choose t k
    exact ⟨_,D.σ_pos,rp X ij (x C),fun u _ n B p =>
      h.compare ij fj (stable u n) p⟩)
  exact ⟨v,fun a => (ai a).elim,
    fun _ t C p => c.hush_here (fun k => hv t k C p)⟩

def Arrow (S : Stage D c.toll) (ij : I ⊆ J) (x : Verse X D I) (y : Verse X D J) : Prop :=
  ∀ A, Cast ij x A (S.spot J A .all) (y A)

lemma Talk.arrow (h : Talk S x) (ij : I ⊆ J) (fj : J ⊆ D.base)
    (ni : I.Nonempty) :
    ∃ y, Arrow S ij x y :=
  Classical.skolem.mp (h.cast ij fj ni)

namespace Arrow

lemma constant (u : ambient X I) :
    Arrow S ij (fun _ => u) (fun _ => rp X ij u) :=
  fun _ => ⟨fun _ => by simp,fun _ _ _ _ => by simp⟩

lemma zero : Arrow S ij 0 0 := by
  simpa only [map_zero] using! (constant (ij:=ij) (S:=S) 0)

lemma sub (h : Arrow S ij x y) {x' y'} (k : Arrow S ij x' y') :
    Arrow S ij (x-x') (y-y') := by
  refine fun A => ⟨fun a => ?_,fun a t C p => ?_⟩
  · rw [Pi.sub_apply,Pi.sub_apply,map_sub,sub_sub_sub_comm]
    exact Submodule.sub_mem _ ((h A).outside a) ((k A).outside a)
  · rw [Pi.sub_apply,Pi.sub_apply,map_sub,sub_sub_sub_comm]
    exact Submodule.sub_mem _ ((h A).packed a t C p) ((k A).packed a t C p)

lemma smul (h : Arrow S ij x y) (r : E.R) :
    Arrow S ij (r • x) (r • y) := by
  refine fun A => ⟨fun a => ?_,fun a t C p => ?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ ((h A).outside a)
  · rw [Pi.smul_apply,Pi.smul_apply,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ ((h A).packed a t C p)

lemma down {S' : Stage D c.toll} (h : Arrow S ij x y)
    (le : ∀ A, S'.spot J A .all ≤ S.spot J A .all) : Arrow S' ij x y :=
  fun A => (h A).down (le A)

lemma earlier {S' : Stage D c.toll} (h : Arrow S ij x y) (le : S' ≤ S) :
    Arrow S' ij x y :=
  h.down (fun A => Seat.bed_mono (Stage.mono le A))

lemma self : Arrow S le_rfl x x :=
  fun _ => ⟨fun _ => by rw [rp_self]; simp,fun n _ _ _ =>
    c.hush_here (fun i => (n i.possible.sub).elim)⟩

lemma quiet_packed (h : Arrow S ij x y) (fj : J ⊆ D.base)
    (ni : I.Nonempty) (n : ¬ A.U ⊆ I)
    (quiet : ∀ B, B ≠ A → x B ∈ c.mode S I B .all) :
    y A ∈ c.mode S J A .all := by
  refine Run.transport ij fj (fun t k => ?_)
  obtain ⟨C,p,_,stable⟩ := find_pilot k.possible ij (ij.trans fj) ni n
  exact ⟨C,p.flight,x C,quiet C p.ne, fun u _ near =>
    (h A).packed n u C (stable u near)⟩

lemma silent (h : Arrow S ij x y) (fj : J ⊆ D.base)
    (ni : I.Nonempty) (quiet : Silent S x) :
    Silent S y := by
  intro A
  by_cases ai : A.U ⊆ I
  · exact sub_end (c.of_sheet ((h A).outside ai)) (c.still_proj ij ai (quiet A))
  · exact h.quiet_packed fj ni ai (fun _ _ => quiet _)

variable {jk : J ⊆ K} {z : Verse X D K}

lemma trans (h : Arrow S ij x y) (g : Arrow S jk y z)
    (fk : K ⊆ D.base) (ni : I.Nonempty) (talk : Talk S x) :
    Arrow S (ij.trans jk) x z := by
  refine fun A => ⟨fun ai => ?_,fun n t C p => ?_⟩
  · have aj := ai.trans ij
    refine sub_chain ((g A).outside aj) ?_
    rw [← rp_rp jk ij,← map_sub]
    exact zeroOn_down (Seat.bed_proj jk aj) (zeroOn_rp jk ((h A).outside ai))
  · by_cases aj : A.U ⊆ J
    · refine sub_chain (local_hush ((g A).outside aj)) ?_
      rw [← rp_rp jk ij,← map_sub]
      exact hush_down (Seat.bed_proj jk aj) (hush_rp jk ((h A).packed n t C p))
    refine c.hush_here fun k => ?_
    obtain ⟨B,b,_⟩ := find_pilot k.possible jk (jk.trans fk) (ni.mono ij) aj
    have via (L) (l : Pilot I t L A)
        (e : y B - rp X ij (x L) ∈ hush X J t (S.spot J B .all)) :
        z A - rp X (ij.trans jk) (x C) ∈ hush X K t (S.spot K A .all) := by
      refine sub_chain ((g A).packed aj t B b)
        (sub_chain ?_ (talk.compare (ij.trans jk) fk l p))
      rw [← rp_rp jk ij,← map_sub]
      exact b.flight.fly jk fk e
    by_cases bi : B.U ⊆ I
    · exact via B (b.restrict bi ij) (local_hush ((h B).outside bi))
    obtain ⟨L,l,_⟩ := find_pilot b.high.possible ij ((ij.trans jk).trans fk) ni bi
    exact via L (l.after (by linarith [b.drop,D.δ_pos]))
      ((h B).packed bi t L l)

/-- Outside A, transport any echo through pilots (in fact
outside every trigger here). -/
lemma echo_out (h : Arrow S ij x y) (fj : J ⊆ D.base)
    (ai : A.U ⊆ I) {u} (g : Echo S x A u) :
    Echo S y A (rp X ij u) := by
  intro B lt
  refine c.vanish_here fun t k => ?_
  have b := k.has
  have bi := (k.possible.pack_subset b.possible lt.le).trans ai
  have e : y B - rp X ij (x B) ∈ hush X J t (S.spot J A (.cut B)) := by
    rw [← rp_self (y B - _)]
    exact b.flight.fly le_rfl fj (local_hush ((h B).outside bi))
  refine sub_chain ?_ (sub_flip e)
  rw [← map_sub]
  exact local_hush (zeroOn_down (Seat.bed_proj ij ai) (zeroOn_rp ij (g B lt)))

/-- Packed into A, the overlap compatibility at A is automatic
from below A. -/
lemma echo_in (h : Arrow S ij x y) (fj : J ⊆ D.base)
    (ni : I.Nonempty) (n : ¬ A.U ⊆ I)
    (g : Before S x A) :
    Echo S y A (y A) := by
  intro B _
  refine c.vanish_here fun t k => ?_
  have b := k.has
  have via (C) (e : y B - rp X ij (x C) ∈ hush X J t (S.spot J B .all)) :
      rp X ij (x C) - y B ∈ hush X J t (S.spot J A (.cut B)) := by
    rw [← rp_self (rp X ij (x C) - _)]
    exact b.flight.fly le_rfl fj (sub_flip e)
  have pcast (C) (p : Pilot I t C A) :
      y A - rp X ij (x C) ∈ hush X J t (S.spot J A (.cut B)) :=
    hush_down Seat.bed_all ((h A).packed n t C p)
  by_cases bi : B.U ⊆ I
  · obtain ⟨C,p,q,_⟩ := find_pilot k.possible ij (ij.trans fj) ni n
    have lt := q (bi (b.possible.root_mem k.possible))
    refine sub_chain (pcast C p)
      (sub_chain ?_ (via B (local_hush ((h B).outside bi))))
    exact g.compare ij fj (p.witness lt) (b.restrict bi ij)
  · obtain ⟨C,p,_⟩ := find_pilot b.possible ij (ij.trans fj) ni bi
    exact sub_chain (pcast C (p.after (by linarith [b.drop,D.δ_pos])))
      (via C ((h B).packed bi t C p))

lemma talk (h : Arrow S ij x y) (fj : J ⊆ D.base)
    (ni : I.Nonempty) (g : Talk S x) :
    Talk S y := by
  intro A
  by_cases ai : A.U ⊆ I
  · exact (h.echo_out fj ai (g A)).iff.mpr
      (zeroOn_down Seat.bed_all ((h A).outside ai))
  · exact h.echo_in fj ni ai g.before

end Arrow

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
