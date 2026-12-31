module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Picture
public import OAI.NumberTheory.Langlands.Obs.OnArrow

/-!
# Graph in the image

For a letter admitted by the ink, printing it through a Film gives
an arrow whose graph predicate is exactly the specialization of
the graph of the letter. Thus printing also respects active whiskering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Coat Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {v : x.View} {d : ink x} {c : Canvas K}
variable {X Y Z : K}

lemma Still.duo (s : Still x d) {m : x.Msg X Y} {n : x.Msg X Z}
    (hm : d.ok m) (hn : d.ok n) :
    d.ok (duo x m n) :=
  d.add (d.seq hm (s.map bip.inl)) (d.seq hn (s.map bip.inr))

lemma fork_apply (f : Mor (c.see X) (c.see Y)) (g : Mor (c.see X) (c.see Z)) (a) :
    fork c f g a = c.see.pair (f a) (g a) := by
  rw [fork, Mor.add_apply, Mor.seq_apply, Mor.seq_apply]; rfl

lemma fork_snd (f : Mor (c.see X) (c.see Y)) (g : Mor (c.see X) (c.see Z)) :
    fork c f g ≫ₐ c.see.map bip.snd = g := by
  apply Mor.ext; intro a; rw [Mor.seq_apply, fork_apply, c.see.snd_pair]

lemma fork_fst (f : Mor (c.see X) (c.see Y)) (g : Mor (c.see X) (c.see Z)) :
    fork c f g ≫ₐ c.see.map bip.fst = f := by
  apply Mor.ext; intro a; rw [Mor.seq_apply, fork_apply, c.see.fst_pair]

lemma graph (f : Mor (c.see X) (c.see Y)) :
    c.see.graphSb f = (fork c (aid _) f).range := by
  apply le_antisymm
  · intro a ha
    refine ⟨c.see.map bip.fst a, ?_⟩
    rw [fork_apply, Mor.aid_apply, c.see.mem_graphSb.mp ha, c.see.pair_eta]
  · rintro _ ⟨a,rfl⟩
    rw [fork_apply, c.see.pair_mem_graphSb, Mor.aid_apply]

namespace Image
variable (i : Image v d c)

lemma pass (f : Mor X Y) : i.print ((letter x).map f) = c.see.map f := by
  rw [print, ← Mor.seq_assoc, ← i.passive]; simp [Mor.seq_assoc]

lemma add {f g : x.Msg X Y} (hf : d.ok f) (hg : d.ok g) :
    i.print (f+g) = i.print f + i.print g := by
  rw [print, i.film.add hf hg, Mor.add_seq, Mor.seq_add]

lemma seq {f : x.Msg X Y} {g : x.Msg Y Z} (hf : d.ok f) (hg : d.ok g) :
    i.print (f ≫ₐ g) = i.print f ≫ₐ i.print g := by
  rw [print, i.film.seq hf hg, print, print]; simp [Mor.seq_assoc]

lemma id : i.print (aid ((letter x) X)) = aid _ := by
  rw [← (letter x).map_aid, pass, c.see.map_aid]

lemma duo_print (s : Still x d) {m : x.Msg X Y} {n : x.Msg X Z}
    (hm : d.ok m) (hn : d.ok n) :
    i.print (duo x m n) = fork c (i.print m) (i.print n) := by
  calc
    _ = i.print (m ≫ₐ (letter x).map bip.inl) + i.print (n ≫ₐ (letter x).map bip.inr) :=
      i.add (d.seq hm (s.map _)) (d.seq hn (s.map _))
    _ = _ := by
      rw [i.seq hm, i.seq hn, pass, pass]
      · exact s.map _
      · exact s.map _

abbrev obs : Obs (live x v).see.rankPP c.see.rankPP :=
  Porthole.Spec.watch (p := tagPort x v) (q := c.port) i.σ


lemma range {f : x.Msg X Y} (hf : d.ok f) :
    (i.print f).range ≤ i.obs.sb ((x.eye v).map f).range := by
  have h := (i.film.follows hf).range
  rw [i.wash] at h
  rw [print, ← Mor.seq_assoc, Mor.range_seq]
  refine ((i.seat _).inv.push_mono ((Mor.range_seq_le ..).trans h)).trans ?_
  rw [← Mor.seq_push, (i.seat _).hom_inv, Mor.aid_push]
  exact le_rfl

omit i in
private lemma kett (m : x.Msg X Y) :
    (x.eye v).map (duo x (aid _) m) =
      fork (live x v) (aid _) ((x.eye v).map m) := by
  change (x.eye v).view.map (_ + _) = _
  rw [(x.eye v).view.map_add, (x.eye v).view.map_seq, (x.eye v).view.map_seq,
    (x.eye v).view.map_aid]
  rfl

theorem rel (s : Still x d) {m : x.Msg X Y} (hm : d.ok m) :
    i.obs.Rel ((x.eye v).map m) (i.print m) := by
  apply i.obs.rel_of_ge
  rw [graph, graph]
  have h := i.range (s.duo (d.id _) hm)
  erw [i.duo_print s (d.id _) hm, i.id (X:=X), kett] at h
  exact h

/-- Resolves the projected-specialized-graph format used in Horizon. -/
theorem project (s : Still x d) {m : x.Msg X Y} (hm : d.ok m) :
    c.sys.map bip.snd (i.σ.sp (x.range v (duo x (aid _) m))) = (i.print m).range := by
  have h := i.rel s hm
  rw [Obs.Rel, graph, graph] at h
  change (c.see.map bip.snd).push (i.obs.sb ((x.eye v).map (duo x (aid _) m)).range) = _
  rw [kett, h, ← Mor.range_seq, fork_snd]

theorem at_emb (s : Still x d) (e : (tags x v).Emb c.sys) (he : i.σ = e.spec)
    {m : x.Msg X Y} (hm : d.ok m) :
    i.σ.sp (x.range v m) = (i.print m).range := by
  rw [← i.project s hm, he]
  change e.app _ = c.sys.map _ (e.app _)
  rw [← e.toHom.app_map]
  congr 1
  change _ = ((live x v).see.map bip.snd).push ((x.eye v).map _).range
  rw [kett, ← Mor.range_seq, fork_snd]

end Image

abbrev post (x : Costume E S) (m : x.Msg X Y) (Z : K) : x.Msg (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
  x.B.F.map (x.wire.mul X Z).inv ≫ₐ x.B.A.wr m (x.wire Z) ≫ₐ
    x.B.F.map (x.wire.mul Y Z).hom

lemma Still.post_ok (s : Still x d) {m : x.Msg X Y} (hm : d.ok m) (Z : K) :
    d.ok (post x m Z) :=
  d.seq (s.join ..).2 (d.seq (d.wr hm _) (s.join ..).1)

lemma map_post (v : x.View) (m : x.Msg X Y) (Z : K) :
    (x.eye v).map (post x m Z) =
      (tagPort x v).active.wr ((x.eye v).map m) Z := by
  rw [post, Bench.Eye.map, (x.eye v).view.map_seq, (x.eye v).view.map_seq, (x.eye v).view_wr]
  erw [← (x.socket v).fit.wr]
  change (x.eye v).eval.map (x.wire.mul X Z).inv ≫ₐ
    ((x.socket v).port.active.wr ((x.eye v).map m) (x.wire Z)) ≫ₐ
      (x.eye v).eval.map (x.wire.mul Y Z).hom = _
  erw [(x.socket v).port.pull_wr x.wire ((x.eye v).map m)]
  erw [← Mor.seq_assoc, ← (x.eye v).eval.map_seq, (x.wire.mul ..).inv_hom,
    (x.eye v).eval.map_aid, Mor.aid_seq]

theorem Image.print_post (i : Image v d c) (s : Still x d)
    {m : x.Msg X Y} (hm : d.ok m) (Z : K) :
    i.print (post x m Z) = c.port.active.wr (i.print m) Z := by
  have h := i.rel s (s.post_ok hm Z)
  rw [map_post] at h
  apply h.unique
  exact (i.rel s hm).wr (i.obs.wr_of_cyl (tagPort x v).ten c.port.ten
    (fun Y p => i.σ.sp_cyl Y p)) _

theorem mirror_print (m : x.Msg X Y) :
    (mirror x v d).print m = (x.eye v).map m := by
  change aid _ ≫ₐ _ ≫ₐ aid _ = _
  rw [Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
