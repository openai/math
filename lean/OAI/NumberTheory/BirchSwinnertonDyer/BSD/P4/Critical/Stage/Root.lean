module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PinGap


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage

open _root_.CategoryTheory CategoryTheory P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound WX

variable {C : Context} {W : WX C} (S : Stage W) (m : W.Mist)
variable {i j : W.I} {d e : W.T}

/-- The one-critical-leaf line. -/
structure Stalled (i : W.I) (d : W.T) : Prop where
  leaf : i ∈ S.l
  flat : Flat (d + (S.cut i).val)
  zero : width d i = 0
  pos : ∀ j, j ≠ S.r → 0 ≤ width d j

namespace Stalled

variable {S}

lemma nr (h : S.Stalled i d) : i ≠ S.r := S.nr h.leaf



lemma star (h : S.Stalled i d) : S.Star d :=
  (add_sub_cancel_right d (S.cut i).val) ▸ ((S.star_flat h.flat).sub (S.star_cut i))

lemma root (h : S.Stalled i d) (t : Tune S.r d e) : S.Stalled i e :=
  ⟨h.leaf,(t.add_right _).flat h.flat,(t.off h.nr).trans h.zero,
    fun j hj => (h.pos j hj).trans (t.off hj).ge⟩

lemma spoke (h : S.Stalled i d) (hj : j ≠ i) (hr : j ≠ S.r) :
    d.twist.seam j S.r = 0 := by
  have e : (d + (S.blade i (S.stripCut i)).val).twist.seam j S.r = 0 := by
    rw [blade_cut,h.flat.2]; rfl
  simpa [blade,SeamTuple.pair_apply,hj,hr] using e

end Stalled

lemma stalled (hi : i ∈ S.l) (hd : Flat d) (hw : width d i = S.len i)
    (pos : ∀ j, j ≠ S.r → 0 ≤ width d j) :
    S.Stalled i (d - (S.cut i).val) := by
  have e : width (d - (S.cut i).val) i = 0 := by
    rw [width_sub,S.width_cut hi,hw,sub_self]
  refine ⟨hi,by rwa [sub_add_cancel],e,fun j hr => ?_⟩
  by_cases hj : j = i
  · rw [hj,e]
  · rw [width_sub,S.width_cut_out hj hr,sub_zero]
    exact pos j hr



section

variable {S} {M : W.I → W.Depth}

private lemma rectangle (i : W.I) (n : i ≠ S.r) (p : Cut W.P)
    (hr : M S.r = S.need + mass p.val)
    (hd : Flat d) (hpos : ∀ j, j ≠ S.r → 0 ≤ width d j)
    (hs : width d i ≤ S.speck i M)
    (hc : ∀ j, j ≠ i → j ≠ S.r → width d j ≤ M j) :
    Vanish (S.fog m) [S.band p] d := by
  obtain ⟨e,he,we,rel⟩ :=
    S.free_mark m (ps:=[S.band p]) (d:=d) List.mem_cons_self (M S.r)
  have le : S.need ≤ M S.r :=
    hr ▸ le_add_of_nonneg_right (map_nonneg _ p.2)
  have f (z) (t : Tune S.r d z) (lo : S.need ≤ width z S.r)
      (hi : width z S.r ≤ M S.r) : Vanish (S.fog m) [] z := by
    refine Thin.vanish (j:=i) (M:=M)
      ⟨t.flat hd,lo,fun j hj => (hpos j hj).trans (t.off hj).ge,
        (t.off n).le.trans hs,fun j hj => ?_⟩ m
    by_cases jn : j = S.r
    · exact jn ▸ hi
    · exact (t.off jn).le.trans (hc j hj jn)
  refine Vanish.of_rel rel.symm ((f e he (le.trans we.ge) we.le).cons ?_)
  have e' : width (e - (S.band p).val) S.r = S.need := by
    rw [width_sub,we,width_peg,hr,add_sub_cancel_right]
  exact f _ (he.trans (Tune.sub_peg _)) e'.ge (e'.le.trans le)


private lemma double (h : S.Stalled i d) (p : Cut W.P)
    (hr : M S.r = S.need + mass p.val)
    (hc : ∀ j, j ≠ S.r → M j = width d j)
    {v : W.Plc} (f : Fresh p v) {u : Cut W.Depth} (us : u.val ≤ S.speck i M)
    (t : Tune i d e) :
    Vanish (S.fog m) [peg i (nail v u), S.band p] e := by
  -- clear seam
  apply Vanish.back (S.incident m h.nr (S.capped_cut i) f u) rfl
  rw [blade_cut]
  -- rectangles with the desired widths
  have r (z) (g : Tune i (d+(S.cut i).val) z)
      (w : 0 ≤ width z i) (l : width z i ≤ u.val) :
      Vanish (S.fog m) [S.band p] z := by
    have e (j) (ji : j ≠ i) (jr : j ≠ S.r) : width z j = width d j := by
      rw [g.off ji,width_add,S.width_cut_out ji jr,add_zero]
    refine rectangle m i h.nr p hr (g.flat h.flat) ?_ (l.trans us)
      (fun j ji jr => by rw [e j ji jr,hc j jr])
    intro j jr
    by_cases ji : j = i
    · exact ji ▸ w
    · exact (h.pos j jr).trans (e j ji jr).ge
  obtain ⟨z,g,w,rel⟩ := S.free_mark m (ps:=[peg i (nail v u),S.band p])
    (d:= e+(S.cut i).val) List.mem_cons_self u.val
  have g' := (t.add_right _).trans g
  refine Vanish.of_rel rel.symm ((r z g' (w.ge.trans' u.2) w.le).cons ?_)

  have low : width (z - (peg i (nail v u)).val) i = 0 := by
    rw [width_sub,w,width_peg,mass_nail,sub_self]
  exact r _ (g'.trans (Tune.sub_peg _)) low.ge (low.le.trans u.2)


private lemma gap (h : S.Stalled i d)
    {δ : W.Depth} (hs : Invoice.Scale δ) {dir : Invoice.Dir}
    {U : Set W.I} (hr : S.r ∈ U)
    (ok : ∀ j ∈ U, j ≠ S.r → j ≠ i → dir = .high)
    (t : Tune i d e) (w : dir.wt (width e i) = δ) :
    WidthGap S.h.valid_word dir e U S.r δ := by
  have g : S.Star e := ⟨t.leg.trans h.star.leg,
    fun _ _ ji ki => by rw [t.seam,h.star.off ji ki]⟩
  refine ⟨hr,fun _ ji _ ki => g.off ji ki,hs,?_,?_⟩
  · intro j hj jr
    rw [g.margin jr _ rfl]
    change 0 ≤ dir.wt (width e j)
    by_cases ji : j = i
    · rw [ji,w]; exact fun a => (hs.pos a).le
    · rw [t.off ji,ok j hj jr ji]; exact h.pos j jr
  · intro j hj jr a ne
    rw [g.margin jr _ rfl,Ctrl.zero_apply,zero_add]
    by_cases ji : j = i
    · change δ a ≤ dir.wt (width e j) a
      rw [ji,w]
    · rw [t.seam,h.spoke ji jr] at ne
      exact (ne rfl).elim


/-- One-critical-root vanishing. -/
theorem Stalled.vanish (h : S.Stalled i d) (p : Cut W.P) :
    Vanish (S.fog m) [S.band p] d := by
  obtain ⟨v,f⟩ := fresh p
  let M := Function.update (width d) S.r (S.need + mass p.val)
  let u : Cut W.Depth := ⟨S.speck i M, S.speck_nonneg i M⟩
  have scale : Invoice.Scale u.val := ⟨S.speck_pos i M,S.speck_inv ..⟩
  let q := nail v u
  have b {e} (t : Tune i d e) : Vanish (S.fog m) [peg i q,S.band p] e :=
    double m h p (Function.update_self ..)
      (fun _ jr => Function.update_of_ne jr ..) f (u:=u) le_rfl t

  have up := gap h scale (dir:=.high) (Set.mem_univ _) (by intros; rfl)
    (Tune.add_peg q) (by change width _ _ = _; rw [width_add,h.zero,zero_add,width_peg,mass_nail])
  have hi := ((Vanish.rel (b (Tune.add_peg q)) rfl).isLE _).mpr
    (Vanish.upper_post _ (up.upper (.clear _) p))

  have dn := gap h scale (dir:=.low) (U:={i,S.r}) (by simp)
    (by rintro j (rfl|rfl) <;> simp) (Tune.sub_peg q)
    (by change -width _ _ = _; rw [width_sub,h.zero,zero_sub,width_peg,mass_nail,neg_neg])
  have lo := ((Vanish.rel (b .refl) (sub_add_cancel ..).symm).isGE _).mp
    (Vanish.lower_post _ (dn.lower (.clear _) p))

  exact Vanish.bounds _ lo hi (by simp [h.nr])

end


/-! ### Error slots -/

variable {S}

lemma Strip.root (h : S.Strip d) (t : Tune S.r d e) : S.Strip e :=
  ⟨t.flat h.flat, fun i hi => (t.off (S.nr hi)).trans (h.leaf i hi),
    fun i n => (h.pos i n).trans (t.off n).ge⟩

lemma Strip.stalled (h : S.Strip d) (hi : i ∈ S.l) :
    S.Stalled i (d - (S.cut i).val) :=
  S.stalled hi h.flat (h.leaf i hi) h.pos

lemma strip_pole (S : Stage W) (a : W.Cap) :
    S.Strip (S.base + W.pole S.r a) := by
  refine S.strip_base.root ⟨?_,?_,?_⟩
  · exact add_zero _
  · exact add_zero _
  · intro j n
    rw [width_add]
    simp [pole_apply,width,n]


variable {ks : List W.I}

/-- With k spokes still to subtract. -/
private structure Ready (S : Stage W) (ks : List W.I) (d : W.T) : Prop where
  sub : ks.Subperm S.l
  star : S.Star d
  leaf : ∀ i ∈ ks, width d i = S.len i
  pos : ∀ i, i ≠ S.r → 0 ≤ width d i


namespace Ready

private lemma start (h : S.Strip d) (s : ks.Subperm S.l) :
    Ready S ks d :=
  ⟨s,S.star_flat h.flat,fun _ hi => h.leaf _ (s.subset hi),h.pos⟩

private lemma hi (h : Ready S (i::ks) d) : i ∈ S.l := h.sub.subset List.mem_cons_self

private lemma zero (h : Ready S (i::ks) d) : width (d - (S.cut i).val) i = 0 := by
  rw [width_sub,h.leaf i List.mem_cons_self,S.width_cut h.hi,sub_self]


private lemma tail (h : Ready S (i::ks) d) : Ready S ks d :=
  ⟨(List.sublist_cons_self ..).subperm.trans h.sub,h.star,
    fun _ hj => h.leaf _ (List.mem_cons_of_mem _ hj),h.pos⟩

private lemma step (h : Ready S (i::ks) d) : Ready S ks (d - (S.cut i).val) := by
  refine ⟨h.tail.sub,h.star.sub (S.star_cut i),?_,?_⟩
  · intro j hj
    have n : j ≠ i := fun eq => (List.nodup_cons.mp (S.nodup h.sub)).1 (eq ▸ hj)
    rw [width_sub, h.tail.leaf j hj,S.width_cut_out n (S.nr (h.tail.sub.subset hj)),sub_zero]
  · intro j jr
    by_cases ji : j = i
    · rw [ji,h.zero]
    · rw [width_sub,S.width_cut_out ji jr,sub_zero]
      exact h.pos j jr

private lemma again (h : Ready S (i::ks) d) (n : j ≠ S.r) (z : width d j = 0) :
    width (d - (S.cut i).val) j = 0 := by
  by_cases ji : j = i
  · rw [ji,h.zero]
  · rw [width_sub,S.width_cut_out ji n,z,sub_zero]

private lemma vanish (i j : W.I) (hi : i ≠ S.r) (hj : j ≠ S.r) (n : i ≠ j)
    (h : Ready S ks d) (wi : width d i = 0) (wj : width d j = 0) :
    Vanish S.full (ks.map S.cut) d := by
  induction ks generalizing d with
  | nil => exact h.star.two hi hj n wi wj h.pos
  | cons k ks ih =>
    exact (ih h.tail wi wj).cons (ih h.step (h.again hi wi) (h.again hj wj))

end Ready


namespace Strip

lemma two (h : S.Strip d) (s : (i::j::ks).Subperm S.l) :
    Vanish S.full (ks.map S.cut) (d - (S.cut i).val - (S.cut j).val) := by
  have g := Ready.start h s
  refine Ready.vanish i j (S.nr g.hi) (S.nr g.tail.hi) ?_ g.step.step
    (g.step.again (S.nr g.hi) g.zero) g.step.zero
  exact fun e => (List.nodup_cons.mp (S.nodup s)).1 (List.mem_cons.mpr (.inl e))

lemma one (h : S.Strip d) (s : (i::ks).Subperm S.l) (p : Cut W.P) :
    Vanish (S.fog m) (S.band p :: ks.map S.cut) (d - (S.cut i).val) := by
  induction ks with
  | nil => exact (h.stalled (s.subset List.mem_cons_self)).vanish m p
  | cons j ks ih =>
    rw [List.map_cons]
    apply Vanish.swap
    refine (ih (((List.sublist_cons_self ..).cons_cons _).subperm.trans s)).cons ?_
    refine Vanish.post _ ((h.two s).cons ?_)
    rw [sub_right_comm _ _ (S.band p).val, sub_right_comm d _ (S.band p).val]
    exact (h.root (Tune.sub_peg _)).two s

end Strip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage
