module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.FastPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

abbrev slowCompiler (z : Input) : Low.Compiler (C z) where
  Fast := Slow
  mono h := Slow.mono h
  pull _ hg h := Slow.pull h hg
  piece := Slow.piece
  split := Slow.split
  sparse ha := by
    rintro ⟨_,s,k⟩
    exact Stamp.legal_calls ha s.legal k
  bot ha := ⟨_,Legal.isBoxed (by legal), fun _ => Stamp.pad_calls⟩
  prod g _ _ hg ha hb := by
    rintro ⟨_,s,k⟩ ⟨_,t,l⟩
    exact ⟨_,Stamp.box_pair ((local_frame ha).pull hg) ((local_frame hb).pull hg) s t,
      fun i => ((k i).pair (l i)).mono (by linarith)⟩
  imageKer g f _ hg ha hb hf := by
    rintro ⟨_,s,k⟩
    obtain ⟨u,v⟩ := Stamp.box_rows ((local_frame ha).pull hg)
      ((local_frame hb).pull hg) s (hf.isBoxed.pull hg)
    exact ⟨⟨_,u,fun i => ((k i).map _).mono (by linarith)⟩,
      ⟨_,v,fun i => ((k i).ker _).mono (by linarith)⟩⟩
  pi _ _ hg hD ha hd h :=
    let l := framePi hg hD ha
    Slow.pi l hd (h _ l.d.index_internal _ l.d.boxed_slot)
  window _ _ _ _ hg ha hu hv hw vw u := by
    obtain ⟨s,b,k⟩ := hu
    have f := (local_frame ha).pull hg
    exact Lab.window _ hg ha (Batch.wide_plan f (Stamp.box_batch f b) (fun i => (k i).ready))
      (fun i => (k i).eq) hv hw vw u

variable {z : Input}

private theorem box_ensure {I : Obj} {a : I → z.sig.Wire} (ha : Framed a)
    {s : ∀ i, Stamp (a i)} (hs : Boxed s)
    {d : I → ℝˢ} (hd : IsInternal d) :
    Boxed (fun i => (s i).ensure (d i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hs.sections
  obtain ⟨_,rfl⟩ := hd
  unfold Boxed; is_internal

/-- Cold compiler including catalogs via stamp validity check. -/
abbrev coldCompiler (z : Input) : Low.Cold (C z) where
  toCompiler := slowCompiler z
  A := z.A
  pos := by trop
  supply ha h :=
    let ⟨n,s,hs,k⟩ := Stamp.present ha h
    ⟨n,s,hs.isBoxed,k⟩
  catalog {P d a} hd ha hr := by
    have e (p) (s : Stamp (a p)) :=
      Stamp.valid_ensure (hr p).1 s
    refine ⟨{
      code := fun p => stamps (a p)
      intern := Legal.internal (by legal)
      zone := fun p s => ((Stamp.ensure (d p) s).batch.zone ((e p s).ready (hr p).2))
      fast := fun _ _ hg hk => ⟨_,box_ensure ((local_frame ha).pull hg) hk (hd.comp hg),
        fun i => ⟨(e _ _).ready (hr _).2,(e _ _).2,rfl⟩⟩
      cover := ?_ }⟩
    rintro I g Z hg ⟨s,hs,k⟩
    exact ⟨s,hs, fun i => by simpa [Stamp.ensure,(k i).valid] using (k i).eq⟩
