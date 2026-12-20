module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Valid
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Arch
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum

/-!
# Block transfer for archimedean folding

The support witness is just the projection from the block retention.
To compare with a spectator entering the blocked register we transfer
the retentions term by term, resolving the local image by the block
idempotents.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut Set C14.Beacon

variable {ι : Type} [Fintype ι]

section
variable {C : Sheet} {A : C.Ob} {e : ι → C.Arr}

private theorem cover (r : Resolves A e) {U : C.Cut} (u : U ≤ A.full) :
    U ≤ Finset.univ.sup (fun i => (e i).map U) := by
  have h : (A.sumAll A e).map U ≤ Finset.univ.sup (fun i => (e i).map U) :=
    sumAll_map_le A A fun i => Finset.le_sup (f := fun i => (e i).map U) (Finset.mem_univ i)
  rwa [r.sum, Ob.map_id, inf_of_le_left u] at h

private theorem direct (r : Resolves A e) :
    Direct A (fun i => (e i).im) := by
  refine ⟨supIndep_proj_im (fun i => ⟨r.typed i, r.idem i⟩) (fun _ _ => r.orth),
    le_antisymm (Finset.sup_le fun i _ => ?_) ((cover r le_rfl).trans ?_)⟩
  · have := r.typed i; wt
  · exact Finset.sup_mono_fun fun _ _ => map_le_im ..

end

variable {σ : Type} [Fintype σ] {Z : σ → Zone none}
variable {W : Coh} [W.Zonal] [BackAPI] [BackLocal]
  {A L T : W.C.Ob} {x : σ → Fl W} {y : ι → Fl W}

local notation "v" => Coh.place W none
local notation "R" => red W

omit [BackAPI] [BackLocal] in
private theorem two : (0:ℝ) ≤ 2 := by norm_num

omit [Fintype σ] in
private theorem move (Z : σ → Zone none) (A T : W.C.Ob) (x : σ → Fl W)
    (i : σ) {s : ℝ} (hs : s ∈ Icc (-1) (-1+2)) :
    zterm Z (-1) 2 A x i s ⊛ (R T).full =
      (v).bar 2 A ((x i).cut s) ⊛
        (W.zoneCut (Z i) (R T) ⊓ (v).pfx 2 T (s - -1)) := by
  have p := sub_nonneg.mpr hs.1
  have l : s - -1 ≤ 2 := by linarith only [hs.2]
  rw [zterm, inf_rmul (inf_le_left.trans ((v).bar_le ..)) ((v).pfx_le p l A) le_rfl,
    inf_rmul ((v).bar_le ..) (W.zoneCut_le ..) le_rfl,
    ← (v).pfx_mul_right p l A T, (v).pfx_mul_left p l,
    ← W.zoneCut_mul_right _ ((v).local_bred two A), W.zoneCut_mul_left _ _ ((v).local_bred two T),
    inf_assoc, ← rmul_inf le_rfl (W.zoneCut_le ..) ((v).pfx_le p l T),
    exchange_rmul ((v).bar_le ..) (inf_le_left.trans (W.zoneCut_le ..))]

/-- Split the second-factor input to a local rectangle by block projectors. -/
private theorem by_blocks (a : W.Bundle L) {e : ι → W.C.Back.Arr}
    (d : Resolves (R L) e) {X} (x : W.BHost A X)
    {U V} (u : U ≤ (R L).full)
    (one : ∀ j, (v).bar 2 A X ⊛ ((e j).map U) ≤ V) :
    (v).bar 2 A X ⊛ U ≤ V := by
  refine (rmul_mono le_rfl (cover d u)).trans ?_
  let P c := c ≤ (R L).full ∧ (v).bar 2 A X ⊛ c ≤ V
  suffices P (Finset.univ.sup fun i => (e i).map U) from this.2
  refine Finset.sup_induction (p := P) ⟨bot_le, by rw [Cut.rmul_bot]; exact bot_le⟩ ?_
    (fun i _ => ⟨by have := d.typed i; wt, one i⟩)
  intro _ p _ q
  exact ⟨sup_le p.1 q.1, by
    rw [(W.extended _).bar_rmul_sup two x a p.1 q.1]
    exact sup_le p.2 q.2⟩

omit [Fintype σ] [BackAPI] [BackLocal] in
private theorem block_zone (D : Blocks W Z L ι) (j) :
    (D.op j).im ≤ W.zoneCut (Z (D.parent j)) (R L) := by
  rw [← D.sub j, im_comp]
  exact map_le_im ..

/-- Local transfer to a block retention. -/
private theorem toBlocks (D : Blocks W Z L ι)
    (r : Recipe v (-1) 2 A L (fun j => (D.op j).im) y)
    (w : Window Z (-1) 2 A x) (t : W.Bundle T)
    {g} (hg : g :ₒ R T ⟶ R L)
    (support : ∀ j, x (D.parent j) ≤ y j ∨ D.op j ⊚ g = (R T).zero (R L)) :
    ((R A).id * g).map (keep Z (-1) 2 A x ⊛ (R T).full) ≤
      retain v (-1) 2 A L (fun j => (D.op j).im) y := by
  have u := w.target.le
  rwₒ [map_le_iff_le_comap]
  refine w.keep_right_le t ?_
  intro i s hs
  have k := (w.le_keep i hs).trans u
  rwₒ [← map_le_iff_le_comap, move Z A T x i hs]
  have xi := w.recipe.cut_host i s
  let S := W.zoneCut (Z i) (R T) ⊓ (v).pfx 2 T (s - -1)
  have c : S ≤ (R T).full := inf_le_left.trans (W.zoneCut_le ..)
  rw [(W.extended _).map_bar_rmul two xi t r.regL.bundle hg c]
  refine by_blocks r.regL.bundle D.resolves xi (by wt) ?_
  intro j
  let H := (D.op j).map (g.map S)
  have jop := D.resolves.typed j
  have hj : H ≤ (D.op j).im := map_le_im ..
  change _ ⊛ H ≤ _
  by_cases zero : H = ⊥
  · rw [zero, Cut.rmul_bot]
    exact bot_le
  have type : D.op j ⊚ g :ₒ R T ⟶ R L := by wt
  have eq : H = (D.op j ⊚ g).map S := (map_comp ..).symm
  have hz : H ≤ W.zoneCut (Z i) (R L) := by
    rw [eq]
    exact (map_mono _ inf_le_left).trans
      (W.map_zoneCut_le _ ((v).local_bred two _) ((v).local_bred two _) type)
  have parent : D.parent j = i := by
    by_contra ne
    exact zero (le_bot_iff.mp ((W.disjoint_zoneCut ((v).local_bred two L)
      (w.orth ne)) (hj.trans (block_zone D j)) hz))
  have le : x i ≤ y j := by
    rcases support j with h|h
    · exact parent ▸ h
    · exact (zero (by rw [eq, h]; simp)).elim
  have cle := (NFlag.le_iff_cut ((w.test i).host.trans (r.test j).host.symm)).mp le s
  refine le_trans ?_ (r.le_retain j hs)
  refine rmul_mono ((W.extended _).bar_mono two (r.cut_host j s) cle) (le_inf hj ?_)
  rw [eq]
  exact (map_mono _ inf_le_right).trans ((v).map_pfx_le
    (sub_nonneg.mpr hs.1) (by linarith only [hs.2]) type)

theorem Partition.sound (z : Partition Z) : (fold W Z).For Z where
  toValid := z.valid
  support := by
    intro ι _ L A D l y a hy hb hm
    let U := retain v (-1) 2 A L (fun j => (D.op j).im) y
    have r : Recipe v (-1) 2 A L (fun j => (D.op j).im) y :=
      ⟨hy, ⟨W.extended _, W.place_weight _⟩, by norm_num, l,
        direct D.resolves, by norm_num; exact hb⟩
    refine ⟨project v (-1) 2 (A*L) U, r.target.host, r.mean_le hm, ?_⟩
    intro x T t f hx tcost hf supp s
    have w := z.centered hx
    have hf' : A.back.id * f :ₒ (A*T).back ⟶ (A*L).back := by wt
    have loc :
        ((v).bredArr 2 (A.back.id * f)).map
          (keep Z (-1) 2 A x ⊛ (R T).full) ≤ U := by
      rw [(v).bredArr_mul two, (v).bredArr_id]
      exact toBlocks D r w tcost.bundle (by wt) supp
    have le := w.target.transfer_right (b:=-1) r.target tcost hf' loc s
    rw [← out, ← w.fold_eq, Harr_mul, Harr_id] at le
    have host := z.host hx.toFamily
    rwₒ [Rectangle.map_mul, Ob.map_id, inf_of_le_left (by wt), map_full] at le
    exact le

theorem arch : Arch where
  fold _ orth sup := ⟨_, Partition.sound ⟨orth,sup⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
